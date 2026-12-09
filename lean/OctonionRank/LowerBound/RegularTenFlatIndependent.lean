import OctonionRank.LowerBound.RegularTenFlatConcurrentCount

/-! The ten projected dyads of either off-diagonal side are linearly independent.
Dependent dyads would give a three-dimensional quadratic image whose polar planes are
either complementary for two labels, coplanar, or concurrent, and each configuration has
been excluded. This is the independence of the two ten-element families of off-diagonal
projections in the regular-pencil analysis of `six_label_independence_and_maximal_flats`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem pairIndependent_of_mulVec {Z : Matrix (Fin 4) (Fin 4) F} {u v : Vec 4 F}
    (h : PairIndependent (Z.mulVec u) (Z.mulVec v)) (hu : u ≠ 0) : PairIndependent u v := by
  apply pairIndependent_of_not_proportional hu
  rintro c rfl
  exact h.not_proportional c (by rw [Matrix.mulVec_smul])

/-- A nonzero vector is the first vector of a basis. -/
theorem exists_matrix_first_standard {a : Vec 4 F} (ha : a ≠ 0) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧ Z.mulVec a = Pi.single 0 1 := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h0; exact ha (funext h0)
  let e : Fin 3 → Vec 4 F := fun k => Pi.single (i0.succAbove k) 1
  have he : LinearIndependent F e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := congrFun hg (i0.succAbove k)
    simpa [e, Finset.sum_apply, Pi.single_apply, Fin.succAbove_right_inj] using this
  have hnot : a ∉ Submodule.span F (Set.range e) := by
    intro h
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
    have := congrFun hg i0
    simp [e, Finset.sum_apply, Pi.single_apply, Fin.succAbove_ne] at this
    exact hi0 this.symm
  have hv : LinearIndependent F (Fin.cons a e : Fin 4 → Vec 4 F) := he.finCons hnot
  obtain ⟨Z, hZ, hZv⟩ := exists_matrix_to_standard hv
  exact ⟨Z, hZ, hZv 0⟩

namespace RegularSide

variable (s : RegularSide F)

/-- The ten projected dyads of a side are linearly independent. -/
theorem dyad_linearIndependent [CharP F 2] [IsAlgClosed F] (hx : ∀ t, s.x t ≠ 0)
    (hy : ∀ t, s.y t ≠ 0) : LinearIndependent F s.dyad := by
  classical
  by_contra hrel
  let P : Fin 10 → Submodule F (Vec 4 F) := fun t => Submodule.span F {s.x t, s.y t}
  let N := Finset.univ.filter fun t => PairIndependent (s.x t) (s.y t)
  have hPdim (t : Fin 10) (ht : t ∈ N) : finrank F (P t) = 2 := by
    have hind : LinearIndependent F ![s.x t, s.y t] := by
      rw [LinearIndependent.pair_iff]
      intro c d hcd
      have hp := (Finset.mem_filter.mp ht).2
      by_cases hd : d = 0
      · subst hd
        rw [zero_smul, add_zero] at hcd
        exact ⟨(smul_eq_zero.mp hcd).resolve_right (hx t), rfl⟩
      · exfalso
        apply hp.not_proportional (-(c / d))
        have : d • s.y t = -(c • s.x t) := eq_neg_of_add_eq_zero_right hcd
        calc s.y t = d⁻¹ • (d • s.y t) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = -(c / d) • s.x t := by rw [this, smul_neg, smul_smul, neg_smul]; ring_nf
    have := finrank_span_eq_card hind
    rw [Matrix.range_cons_cons_empty] at this
    simpa using this
  by_cases hcomp : ∃ a ∈ N, ∃ b ∈ N, P a ⊓ P b = ⊥
  · obtain ⟨a, ha, b, hb, hab⟩ := hcomp
    have hsup : finrank F ↥(P a ⊔ P b) = 4 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (P a) (P b)
      rw [hab, finrank_bot, hPdim a ha, hPdim b hb] at this
      omega
    have hv : LinearIndependent F ![s.x a, s.y a, s.x b, s.y b] := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      have hr : Set.range ![s.x a, s.y a, s.x b, s.y b] = {s.x a, s.y a} ∪ {s.x b, s.y b} := by
        ext w; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
      change 4 = finrank F (Submodule.span F (Set.range ![s.x a, s.y a, s.x b, s.y b]))
      rw [hr, Submodule.span_union]
      exact hsup.symm
    obtain ⟨Z, hZ, hZv⟩ := exists_matrix_to_standard hv
    exact (s.congr Z hZ).complementary_canonical_false
      (fun h => hrel (s.congr_linearIndependent Z hZ h)) (s.congr_x_ne_zero Z hZ hx)
      (s.congr_y_ne_zero Z hZ hy) a b (hZv 0) (hZv 1) (hZv 2) (hZv 3)
  push_neg at hcomp
  rcases planes_concurrent_or_coplanar P N hPdim (fun i hi j hj => hcomp i hi j hj) with
    ⟨a, ha0, haP⟩ | ⟨H, hH, hHP⟩
  · obtain ⟨Z, hZ, hZa⟩ := exists_matrix_first_standard ha0
    let s' := s.congr Z hZ
    have hrel' : ¬ LinearIndependent F s'.dyad := fun h => hrel (s.congr_linearIndependent Z hZ h)
    have hx' := s.congr_x_ne_zero Z hZ hx
    have hy' := s.congr_y_ne_zero Z hZ hy
    have hconc : ∀ t, PairIndependent (s'.x t) (s'.y t) →
        (Pi.single 0 1 : Vec 4 F) ∈ Submodule.span F {s'.x t, s'.y t} := by
      intro t ht
      have htN : t ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        pairIndependent_of_mulVec ht (hx t)⟩
      obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (haP t htN)
      refine Submodule.mem_span_pair.mpr ⟨α, β, ?_⟩
      rw [← hZa, ← hαβ]
      change α • Z.mulVec (s.x t) + β • Z.mulVec (s.y t) = Z.mulVec (α • s.x t + β • s.y t)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hproj := s'.conc_proj hx' hconc
    have hpol := conc_polar hproj
    by_cases hlow : finrank F (Submodule.span F (Set.range s'.concLine)) < 3
    · exact s'.conc_low_false hrel' hx' hy' hproj hlow
    · have hle : finrank F (Submodule.span F (Set.range s'.concLine)) ≤ 3 :=
        (Submodule.finrank_le _).trans (by simp)
      have h3 : finrank F s'.polarSpan = 3 := by
        rw [s'.finrank_polarSpan_firstRow hpol]; omega
      obtain ⟨G, hG⟩ := s'.conc_diag_linear hrel' hpol h3
      by_cases hdet : G.det = 0
      · exact s'.conc_singular_false hproj G hG hdet
      · exact s'.conc_invertible_false hrel' hx' hy' hproj hpol h3 G hG hdet
  · obtain ⟨l, hl, hlH⟩ := exists_dot_orthogonal H (by omega)
    apply s.coplanar_false hrel hx hy hl
    intro t ht
    have htN : t ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact ⟨hlH _ (hHP t htN (Submodule.subset_span (by simp))),
      hlH _ (hHP t htN (Submodule.subset_span (by simp)))⟩

end RegularSide

end OctonionRank
