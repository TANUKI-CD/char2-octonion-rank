import OctonionRank.LowerBound.PairedQuadricConeGraph

/-! Case analysis for the nodes of a cone side in a chart (`regular_pencil_paired_quadrics`,
section "The quadric cone"): the coefficient `A` is nonzero with finite double root `x*`, `B` does
not vanish there, and the ten ruling parameters are distinct roots of `P₁₀`. -/

namespace OctonionRank

open Module Matrix Polynomial Finset Classical

variable {F : Type*} [Field F]

namespace ConeNodes

variable (N : ConeNodes F)

theorem mem_span_ruling (t : Fin 10) (hc : N.w t 2 ≠ 0) :
    N.w t ∈ Submodule.span F (Set.range ![(Pi.single 0 1 : Fin 4 → F),
      ![0, N.nx t, 1, N.nx t ^ 2]]) := by
  rw [N.node_point t hc]
  apply Submodule.smul_mem
  have : (![N.na t, N.nx t, 1, N.nx t ^ 2] : Fin 4 → F) =
      N.na t • (Pi.single 0 1 : Fin 4 → F) + (1 : F) • ![0, N.nx t, 1, N.nx t ^ 2] := by
    funext i; fin_cases i <;> simp [Pi.single_apply]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- At most two chart nodes on one ruling. -/
theorem card_ruling (ρ : F) :
    (univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = ρ).card ≤ 2 := by
  apply N.card_le_of_mem_subspace (Submodule.span F (Set.range ![(Pi.single 0 1 : Fin 4 → F),
    ![0, ρ, 1, ρ ^ 2]])) 2 ((finrank_range_le_card _).trans (by simp)) (by norm_num)
  intro t ht
  obtain ⟨hc, hx⟩ := (mem_filter.mp ht).2
  have := N.mem_span_ruling t hc
  rwa [hx] at this

/-- At most one vertex node. -/
theorem card_vertex : (univ.filter fun t => N.w t 2 = 0 ∧ N.w t 3 = 0).card ≤ 1 := by
  apply N.card_le_of_mem_subspace (Submodule.span F (Set.range ![(Pi.single 0 1 : Fin 4 → F)])) 1
    ((finrank_range_le_card _).trans (by simp)) (by norm_num)
  intro t ht
  obtain ⟨hc, hd⟩ := (mem_filter.mp ht).2
  have hb : N.w t 1 = 0 := by
    have := N.pf t; rw [hc, zero_mul] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
  have : N.w t = N.w t 0 • (Pi.single 0 1 : Fin 4 → F) := by
    funext i; fin_cases i <;> simp [Pi.single_apply, hb, hc, hd]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem vertex_alpha (t : Fin 10) (hc : N.w t 2 = 0) (hd : N.w t 3 = 0) :
    N.α 2 = 0 ∧ N.α 3 = 0 := by
  have hb : N.w t 1 = 0 := by
    have := N.pf t; rw [hc, zero_mul] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hw : N.w t = N.w t 0 • (Pi.single 0 1 : Fin 4 → F) := by
    funext i; fin_cases i <;> simp [Pi.single_apply, hb, hc, hd]
  have ha : N.w t 0 ≠ 0 := by
    intro h0; apply N.w_ne t; rw [hw, h0, zero_smul]
  obtain ⟨v2, v3⟩ := N.vertex t hc hd
  rw [hw, map_smul] at v2 v3
  simp only [Pi.smul_apply, smul_eq_mul] at v2 v3
  exact ⟨(mul_eq_zero.mp v2).resolve_left ha, (mul_eq_zero.mp v3).resolve_left ha⟩

theorem node_dist (t s : Fin 10) (ht : N.w t 2 ≠ 0) (hs : N.w s 2 ≠ 0) (hx : N.nx t = N.nx s)
    (ha : N.na t = N.na s) : t = s := by
  by_contra hts
  let c : Fin 10 → F := fun r => if r = t then N.w s 2 else -N.w t 2
  have ct : c t = N.w s 2 := by simp [c]
  have cs : c s = -N.w t 2 := by simp [c, Ne.symm hts]
  have hsum : ∑ r ∈ ({t, s} : Finset (Fin 10)), c r • N.w r = 0 := by
    rw [Finset.sum_pair hts, ct, cs]
    funext i
    have h1 := congrFun (N.node_point t ht) i
    have h2 := congrFun (N.node_point s hs) i
    rw [hx, ha] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination N.w s 2 * h1 - N.w t 2 * h2
  have := N.indep {t, s} (by rw [Finset.card_pair hts]; norm_num) c hsum t (by simp)
  rw [ct] at this
  exact hs this

theorem B_natDegree : N.B.natDegree ≤ 4 := by
  unfold B fp; compute_degree!

theorem A_eq [CharP F 2] {xs : F} (hxs : N.α 3 * xs ^ 2 = N.α 2) :
    N.A = C (N.α 3) * (X + C xs) ^ 2 := by
  have e : (X + C xs : F[X]) ^ 2 = X ^ 2 + C xs ^ 2 := by char2_ring
  rw [e, A, ← hxs, C_mul, C_pow]; ring

theorem fp_natDegree (j : Fin 4) : (N.fp j).natDegree ≤ 2 := by unfold fp; compute_degree!
theorem A_natDegree : N.A.natDegree ≤ 2 := by unfold A; compute_degree!
theorem Cc_natDegree : N.Cc.natDegree ≤ 2 := by
  unfold Cc
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (N.fp_natDegree 2))
    ((natDegree_C_mul_le _ _).trans (N.fp_natDegree 3)))
theorem Nj_natDegree (j : Fin 4) : (N.Nj j).natDegree ≤ 4 := by
  unfold Nj
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans N.B_natDegree)
    (natDegree_mul_le.trans (by have := N.A_natDegree; have := N.fp_natDegree j; omega)))

theorem P10_natDegree : N.P10.natDegree ≤ 10 := by
  have hA := N.A_natDegree; have hB := N.B_natDegree; have hC := N.Cc_natDegree
  have h0 := N.Nj_natDegree 0; have h1 := N.Nj_natDegree 1
  have hA2 : (N.A ^ 2).natDegree ≤ 4 := natDegree_pow_le.trans (by omega)
  have hB2 : (N.B ^ 2).natDegree ≤ 8 := natDegree_pow_le.trans (by omega)
  unfold P10
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact natDegree_mul_le.trans (by omega)
  · refine natDegree_mul_le.trans ?_
    have : (X * N.B).natDegree ≤ 5 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    omega
  · refine natDegree_mul_le.trans ?_
    have : (X ^ 2 * N.A ^ 2).natDegree ≤ 6 := natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    omega
  · exact natDegree_mul_le.trans (by omega)

/-- The node structure of a cone side in a chart. -/
theorem cone_graph [CharP F 2] [IsAlgClosed F]
    (hchart : ∀ t, N.w t 2 ≠ 0 ∨ (N.w t 2 = 0 ∧ N.w t 3 = 0))
    (hα : (N.α 2 = 0 ∧ N.α 3 = 0) ∨ N.α 3 ≠ 0) :
    N.α 3 ≠ 0 ∧ (∀ t, N.w t 2 ≠ 0) ∧ Function.Injective N.nx ∧
      (∀ t, N.A.eval (N.nx t) ≠ 0) ∧ (∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0) ∧ N.P10 ≠ 0 := by
  rcases hα with ⟨h2, h3⟩ | h3
  · exfalso
    have hA0 : N.A = 0 := by simp [A, h2, h3]
    have hB0 : N.B ≠ 0 := by
      intro hB
      apply N.nondeg (N.L (Pi.single 3 1) 2)
      have hc := fun n => congrArg (fun p => p.coeff n) hB
      simp only [B, fp, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, coeff_zero,
        coeff_X_pow_mul', mul_add] at hc
      have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3; have c4 := hc 4
      simp at c0 c1 c2 c3 c4
      intro u
      have hu : u = u 0 • (Pi.single 0 1 : Fin 4 → F) + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 +
          u 3 • Pi.single 3 1 := by
        funext i; fin_cases i <;> simp [Pi.single_apply]
      rw [hu]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have a2 : N.L (Pi.single 0 1) 2 = 0 := h2
      have a3 : N.L (Pi.single 0 1) 3 = 0 := h3
      simp [Pi.single_apply, a2, a3, c0, c1, c3, c4]
      constructor
      · ring
      · linear_combination (norm := char2_ring) u 2 * c2
    -- chart nodes lie on the roots of `B`
    have hroot : ∀ t, N.w t 2 ≠ 0 → N.B.eval (N.nx t) = 0 := by
      intro t hc
      have := N.node_eq1 t hc
      rwa [hA0, eval_zero, zero_mul, zero_add] at this
    have hsub : (univ : Finset (Fin 10)) ⊆ (univ.filter fun t => N.w t 2 = 0 ∧ N.w t 3 = 0) ∪
        N.B.roots.toFinset.biUnion fun ρ => univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = ρ := by
      intro t _
      rcases hchart t with hc | hv
      · apply mem_union_right
        simp only [mem_biUnion, Multiset.mem_toFinset, mem_roots hB0, IsRoot, mem_filter,
          mem_univ, true_and]
        exact ⟨N.nx t, hroot t hc, hc, rfl⟩
      · exact mem_union_left _ (by simp [hv])
    have := card_le_card hsub
    have h1 := card_union_le (univ.filter fun t => N.w t 2 = 0 ∧ N.w t 3 = 0)
      (N.B.roots.toFinset.biUnion fun ρ => univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = ρ)
    have h2' := card_biUnion_le (s := N.B.roots.toFinset)
      (t := fun ρ => univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = ρ)
    have h3' : ∑ ρ ∈ N.B.roots.toFinset, (univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = ρ).card ≤
        ∑ ρ ∈ N.B.roots.toFinset, 2 := sum_le_sum fun ρ _ => N.card_ruling ρ
    have h4 : N.B.roots.toFinset.card ≤ 4 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans N.B_natDegree)
    rw [sum_const, smul_eq_mul] at h3'
    have h5 := N.card_vertex
    rw [card_univ, Fintype.card_fin] at this
    omega
  · -- no vertex nodes
    have hcall : ∀ t, N.w t 2 ≠ 0 := by
      intro t
      rcases hchart t with hc | ⟨hc, hd⟩
      · exact hc
      · exact absurd (N.vertex_alpha t hc hd).2 h3
    obtain ⟨xs, hxs⟩ := IsAlgClosed.exists_pow_nat_eq (N.α 2 / N.α 3) (by norm_num : 0 < 2)
    have hxs' : N.α 3 * xs ^ 2 = N.α 2 := by rw [hxs]; field_simp
    have hAe := N.A_eq hxs'
    have hAroot : ∀ z, N.A.eval z = 0 ↔ z = xs := by
      intro z
      rw [hAe]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
      constructor
      · intro h
        have := (mul_eq_zero.mp h).resolve_left h3
        have := pow_eq_zero_iff (by norm_num) |>.mp this
        linear_combination (norm := char2_ring) this
      · intro h; rw [h]; simp [CharTwo.add_self_eq_zero]
    -- nodes on the exceptional ruling: at most two
    have hexc : (univ.filter fun t => N.nx t = xs).card ≤ 2 := by
      have := N.card_ruling xs
      have e : (univ.filter fun t => N.w t 2 ≠ 0 ∧ N.nx t = xs) = univ.filter fun t => N.nx t = xs := by
        ext t; simp [hcall t]
      rwa [e] at this
    by_cases hBx : N.B.eval xs = 0
    · exfalso
      have hXC : (X + C xs : F[X]) = X - C xs := by rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]
      have hdvd : ∀ P : F[X], P.eval xs = 0 → ∃ Q, P = (X + C xs) * Q := by
        intro P hP
        rw [hXC]
        exact dvd_iff_isRoot.mpr hP
      obtain ⟨B₁, hB₁⟩ := hdvd N.B hBx
      -- nodes off the exceptional ruling have `na = B/A`
      have hoff : ∀ t, N.nx t ≠ xs → N.A.eval (N.nx t) ≠ 0 := fun t ht h0 => ht ((hAroot _).mp h0)
      have hna : ∀ t, N.nx t ≠ xs → N.na t = N.B.eval (N.nx t) / N.A.eval (N.nx t) := by
        intro t ht
        rw [eq_div_iff (hoff t ht)]
        have := N.node_eq1 t (hcall t)
        linear_combination (norm := char2_ring) this
      have hcard : (univ.filter fun t => N.nx t ≠ xs).card + (univ.filter fun t => N.nx t = xs).card
          = 10 := by
        rw [add_comm, card_filter_add_card_filter_not]; simp
      by_cases hB1x : B₁.eval xs = 0
      · obtain ⟨Q, hQ⟩ := hdvd B₁ hB1x
        have hBQ : N.B = (X + C xs) ^ 2 * Q := by rw [hB₁, hQ]; ring
        have hQd : Q.natDegree ≤ 2 := by
          by_cases hQ0 : Q = 0
          · rw [hQ0]; simp
          · have := N.B_natDegree
            rw [hBQ, natDegree_mul (pow_ne_zero 2 (X_add_C_ne_zero xs)) hQ0, natDegree_pow,
              natDegree_X_add_C] at this
            omega
        let K := Submodule.span F (Set.range ![![Q.coeff 0 / N.α 3, 0, 1, 0],
          ![Q.coeff 1 / N.α 3, 1, 0, 0], (![Q.coeff 2 / N.α 3, 0, 0, 1] : Fin 4 → F)])
        have hoffc := N.card_le_of_mem_subspace K 3 ((finrank_range_le_card _).trans (by simp))
          (by norm_num) (univ.filter fun t => N.nx t ≠ xs) (by
            intro t ht
            have ht' := (mem_filter.mp ht).2
            rw [N.node_point t (hcall t)]
            apply Submodule.smul_mem
            have hval : N.na t = Q.eval (N.nx t) / N.α 3 := by
              rw [hna t ht', hBQ, hAe]
              simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
              have : N.nx t + xs ≠ 0 := by
                intro h0; apply ht'; linear_combination (norm := char2_ring) h0
              field_simp
            have hQe := quad_expand Q hQd
            have : (![N.na t, N.nx t, 1, N.nx t ^ 2] : Fin 4 → F) =
                (1 : F) • ![Q.coeff 0 / N.α 3, 0, 1, 0] + N.nx t • ![Q.coeff 1 / N.α 3, 1, 0, 0] +
                  N.nx t ^ 2 • (![Q.coeff 2 / N.α 3, 0, 0, 1] : Fin 4 → F) := by
              rw [hval]
              conv_lhs => rw [hQe]
              funext i; fin_cases i <;> simp <;> field_simp <;> ring
            rw [this]
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
              apply Submodule.smul_mem <;> apply Submodule.subset_span
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])
        omega
      · -- the cleared equation has a triple root at `x*`
        set K := C (N.α 3 ^ 2) * (X + C xs) * (N.Nj 1 + X * N.B + X ^ 2 * N.Nj 0) +
          C (N.α 3) * B₁ ^ 2 * (B₁ + (X + C xs) * N.fp 3) with hKdef
        have hP : N.P10 = (X + C xs) ^ 3 * K := by
          have hf2 : N.fp 2 = N.B + X ^ 2 * N.fp 3 := by
            rw [B]; char2_ring
          have ha2 : C (N.α 2) = C (N.α 3) * C xs ^ 2 := by rw [← hxs', C_mul, C_pow]
          rw [P10, Cc, hf2, ha2, hAe, hKdef, hB₁, map_pow]
          char2_ring
        have hK0 : K.eval xs ≠ 0 := by
          rw [hKdef]
          simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, CharTwo.add_self_eq_zero,
            mul_zero, zero_mul, zero_add, add_zero]
          exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hB1x)) hB1x
        have hKd : K.natDegree ≤ 7 := by
          have hKne : K ≠ 0 := fun h => hK0 (by rw [h, eval_zero])
          have := N.P10_natDegree
          rw [hP, natDegree_mul (pow_ne_zero 3 (X_add_C_ne_zero xs)) hKne, natDegree_pow,
            natDegree_X_add_C] at this
          omega
        have hKroot : ∀ t, N.nx t ≠ xs → K.eval (N.nx t) = 0 := by
          intro t ht
          have := N.P10_node t (hcall t) (hoff t ht)
          rw [hP, eval_mul, eval_pow, eval_add, eval_X, eval_C] at this
          have hne : N.nx t + xs ≠ 0 := by
            intro h0; apply ht; linear_combination (norm := char2_ring) h0
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hne)
        have hoffc : (univ.filter fun t => N.nx t ≠ xs).card ≤ 7 := by
          by_contra hlt
          push Not at hlt
          have hinj : Set.InjOn N.nx (univ.filter fun t => N.nx t ≠ xs : Finset (Fin 10)) := by
            intro t ht s hs hts
            apply N.node_dist t s (hcall t) (hcall s) hts
            rw [hna t (mem_filter.mp ht).2, hna s (mem_filter.mp hs).2, hts]
          have hK00 : K = 0 := by
            apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' K
              ((univ.filter fun t => N.nx t ≠ xs).image N.nx)
            · intro z hz
              obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
              exact hKroot t (mem_filter.mp ht).2
            · rw [card_image_of_injOn hinj]; omega
          exact hK0 (by rw [hK00, eval_zero])
        omega
    · refine ⟨h3, hcall, ?_, ?_, ?_, ?_⟩
      · have hA : ∀ t, N.A.eval (N.nx t) ≠ 0 := by
          intro t h0
          have hx := (hAroot _).mp h0
          have := N.node_eq1 t (hcall t)
          rw [h0, zero_mul, zero_add, hx] at this
          exact hBx this
        intro t s hts
        apply N.node_dist t s (hcall t) (hcall s) hts
        have e1 := N.node_eq1 t (hcall t)
        have e2 := N.node_eq1 s (hcall s)
        rw [hts] at e1
        have : N.A.eval (N.nx s) * (N.na t - N.na s) = 0 := by linear_combination e1 - e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hA s))
      · intro t h0
        have hx := (hAroot _).mp h0
        have := N.node_eq1 t (hcall t)
        rw [h0, zero_mul, zero_add, hx] at this
        exact hBx this
      · intro z hz
        rw [(hAroot z).mp hz]; exact hBx
      · intro h0
        have := congrArg (Polynomial.eval xs) h0
        have hA0 : N.A.eval xs = 0 := (hAroot xs).mpr rfl
        simp only [P10, eval_add, eval_mul, eval_pow, eval_X, hA0, eval_zero] at this
        simp only [Cc, eval_add, eval_mul, eval_C] at this
        have hB2 : N.B.eval xs = (N.fp 2).eval xs + xs ^ 2 * (N.fp 3).eval xs := by
          simp [B]
        have hC : N.α 3 * (N.fp 2).eval xs + N.α 2 * (N.fp 3).eval xs = N.α 3 * N.B.eval xs := by
          rw [hB2, ← hxs']; ring
        rw [hC] at this
        simp at this
        rcases this with h | h | h
        · exact hBx h
        · exact h3 h
        · exact hBx h

end ConeNodes

end OctonionRank
