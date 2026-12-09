import OctonionRank.LowerBound.SixWiseFlatBasics

/-! The final linear-algebra step of the nine-label obstruction. Label vectors are functions on
the eighteen labels with pointwise multiplication. The diagonal operator of multiplication by
`τ` plays the role of multiplication by the polynomial variable. Two at most three-dimensional
spaces `Bs` and `Cs` (relations of the second coefficients and rescaled relations of the third
coefficients) contain the listed combinations of four independent vectors. Their intersection
then has dimension at least two, their sum is the span of the four vectors, and that span is
invariant under `τ`. An eigenvector of `τ` is a coordinate vector, which cannot be orthogonal to
the nowhere-vanishing vector `B0`. -/

namespace OctonionRank

namespace SixWiseFlat

open Module Polynomial

variable {F : Type*} [Field F]

theorem two_le_finrank_of_pair_general {V : Type*} [AddCommGroup V] [Module F V]
    {W : Submodule F V} [FiniteDimensional F W] {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) (hx0 : x ≠ 0) (hxy : ∀ s : F, y ≠ s • x) : 2 ≤ finrank F W := by
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hx0, rfl⟩
    · exfalso
      apply hxy (-(t⁻¹ * s))
      have h1 : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
      calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = -(t⁻¹ * s) • x := by rw [h1, smul_neg, smul_smul, neg_smul]
  have hle : Submodule.span F (Set.range ![x, y]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h
  exact h

theorem eq_smul_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module F V]
    {W : Submodule F V} [FiniteDimensional F W] (hW : finrank F W ≤ 1) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) (hx0 : x ≠ 0) : ∃ s : F, y = s • x := by
  by_contra! h
  have := two_le_finrank_of_pair_general hx hy hx0 h
  omega

/-- The shift obstruction on nine labels. -/
theorem nine_label_shift_contradiction [IsAlgClosed F] (S : Finset (Fin 18)) (hS : S.card = 9)
    (τ B0 : Fin 18 → F) (hτ : Set.InjOn τ S) (hB0 : ∀ t ∈ S, B0 t ≠ 0)
    (Bs Cs : Submodule F (Fin 18 → F)) (hBs3 : finrank F Bs ≤ 3) (hCs3 : finrank F Cs ≤ 3)
    (hBsS : ∀ l ∈ Bs, ∀ t ∉ S, l t = 0) (hCsS : ∀ l ∈ Cs, ∀ t ∉ S, l t = 0)
    (hBsPerp : ∀ l ∈ Bs, ∑ t, l t * B0 t = 0) (hCsPerp : ∀ l ∈ Cs, ∑ t, l t * B0 t = 0)
    (φ00 φ01 φ10 φ11 : Fin 18 → F)
    (hInd : ∀ c00 c01 c10 c11 : F, c00 • φ00 + c01 • φ01 + c10 • φ10 + c11 • φ11 = 0 →
      c00 = 0 ∧ c01 = 0 ∧ c10 = 0 ∧ c11 = 0)
    (hφ00 : ∀ C ⊆ S, 6 ≤ C.card → (∀ t ∈ C, φ00 t = 0) → False)
    (hB1 : φ00 ∈ Bs) (hB2 : φ10 ∈ Bs) (hB3 : τ * φ01 ∈ Bs) (hB4 : τ * φ11 ∈ Bs)
    (hB5 : τ * φ00 + φ01 ∈ Bs) (hB6 : τ * φ10 + φ11 ∈ Bs)
    (hC1 : φ00 ∈ Cs) (hC2 : φ01 ∈ Cs) (hC3 : τ * φ10 ∈ Cs) (hC4 : τ * φ11 ∈ Cs)
    (hC5 : τ * φ00 + φ10 ∈ Cs) (hC6 : τ * φ01 + φ11 ∈ Cs) : False := by
  classical
  -- the intersection contains four combinations
  have hm1 : φ00 ∈ Bs ⊓ Cs := ⟨hB1, hC1⟩
  have hm2 : τ * φ11 ∈ Bs ⊓ Cs := ⟨hB4, hC4⟩
  have hm3 : τ * φ00 + φ01 + φ10 ∈ Bs ⊓ Cs := by
    refine ⟨Bs.add_mem hB5 hB2, ?_⟩
    have h := Cs.add_mem hC5 hC2
    rw [show τ * φ00 + φ01 + φ10 = τ * φ00 + φ10 + φ01 by abel]
    exact h
  have hm4 : τ * φ01 + τ * φ10 + φ11 ∈ Bs ⊓ Cs := by
    constructor
    · have h := Bs.add_mem hB6 hB3
      rw [show τ * φ01 + τ * φ10 + φ11 = τ * φ10 + φ11 + τ * φ01 by abel]
      exact h
    · have h := Cs.add_mem hC6 hC3
      rw [show τ * φ01 + τ * φ10 + φ11 = τ * φ01 + φ11 + τ * φ10 by abel]
      exact h
  have h00 : φ00 ≠ 0 := by
    intro h
    have := hInd 1 0 0 0 (by simp [h])
    exact one_ne_zero this.1
  -- the intersection has dimension at least two
  have hM2 : 2 ≤ finrank F (Bs ⊓ Cs : Submodule F (Fin 18 → F)) := by
    by_contra hlt
    have hle : finrank F (Bs ⊓ Cs : Submodule F (Fin 18 → F)) ≤ 1 := by omega
    obtain ⟨c2, e2⟩ := eq_smul_of_finrank_le_one hle hm1 hm2 h00
    obtain ⟨c3, e3⟩ := eq_smul_of_finrank_le_one hle hm1 hm3 h00
    obtain ⟨c4, e4⟩ := eq_smul_of_finrank_le_one hle hm1 hm4 h00
    let p : F[X] := C 1 * X ^ 3 + C (-c3) * X ^ 2 + C c4 * X + C (-c2)
    have hpdeg : p.natDegree = 3 := natDegree_cubic one_ne_zero
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hpdeg
      omega
    have hroot (t : Fin 18) (ht : φ00 t ≠ 0) : p.IsRoot (τ t) := by
      have f2 := congrFun e2 t
      have f3 := congrFun e3 t
      have f4 := congrFun e4 t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f2 f3 f4
      have hz : (τ t ^ 3 - c3 * τ t ^ 2 + c4 * τ t - c2) * φ00 t = 0 := by
        linear_combination f2 - τ t * f4 + τ t ^ 2 * f3
      have h' := (mul_eq_zero.mp hz).resolve_right ht
      simp only [p, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination h'
    have hN : (S.filter fun t => φ00 t ≠ 0).card ≤ 3 := by
      have h1 : (S.filter fun t => φ00 t ≠ 0).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn τ
        · intro t ht
          have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0]
          exact hroot t ht'.2
        · exact hτ.mono (fun t ht => (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1)
      have h2 := p.roots.toFinset_card_le
      have h3 := p.card_roots'
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun t => φ00 t = 0)
    simp only [ne_eq] at hN
    exact hφ00 (S.filter fun t => φ00 t = 0) (Finset.filter_subset _ _) (by omega)
      (fun t ht => (Finset.mem_filter.mp ht).2)
  -- the sum has dimension at most four
  have hSup : finrank F (Bs ⊔ Cs : Submodule F (Fin 18 → F)) ≤ 4 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq Bs Cs
    omega
  -- the four vectors span the sum
  let v : Fin 4 → (Fin 18 → F) := ![φ00, φ01, φ10, φ11]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    obtain ⟨h0, h1, h2, h3⟩ := hInd (g 0) (g 1) (g 2) (g 3) hg
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hΦ4 : finrank F (Submodule.span F (Set.range v)) = 4 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h11 : φ11 ∈ Bs ⊔ Cs := by
    have h := Submodule.sub_mem _ (Submodule.mem_sup_left hB6 : τ * φ10 + φ11 ∈ Bs ⊔ Cs)
      (Submodule.mem_sup_right hC3 : τ * φ10 ∈ Bs ⊔ Cs)
    simpa using h
  have hΦle : Submodule.span F (Set.range v) ≤ Bs ⊔ Cs := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left hB1
    · exact Submodule.mem_sup_right hC2
    · exact Submodule.mem_sup_left hB2
    · exact h11
  have hΦeq : Submodule.span F (Set.range v) = Bs ⊔ Cs :=
    Submodule.eq_of_le_of_finrank_le hΦle (by omega)
  -- invariance under multiplication by τ
  let mulτ : (Fin 18 → F) →ₗ[F] (Fin 18 → F) := LinearMap.mulLeft F τ
  have hτ00 : τ * φ00 ∈ Bs ⊔ Cs := by
    have h := Submodule.sub_mem _ (Submodule.mem_sup_left hB5 : τ * φ00 + φ01 ∈ Bs ⊔ Cs)
      (Submodule.mem_sup_right hC2 : φ01 ∈ Bs ⊔ Cs)
    simpa using h
  have hinvΦ : Submodule.span F (Set.range v) ≤ (Bs ⊔ Cs).comap mulτ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hτ00
    · exact Submodule.mem_sup_left hB3
    · exact Submodule.mem_sup_right hC3
    · exact Submodule.mem_sup_left hB4
  have hinv : ∀ l ∈ Bs ⊔ Cs, mulτ l ∈ Bs ⊔ Cs := by
    intro l hl
    rw [← hΦeq] at hl
    exact hinvΦ hl
  -- an eigenvector of the shift
  let V := (Bs ⊔ Cs : Submodule F (Fin 18 → F))
  have hV4 : finrank F V = 4 := by
    change finrank F (Bs ⊔ Cs : Submodule F (Fin 18 → F)) = 4
    rw [← hΦeq, hΦ4]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by rw [hV4]; norm_num)
  let T : Module.End F V := mulτ.restrict hinv
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hTw : T w = c • w := Module.End.mem_eigenspace_iff.mp hw.1
  have hpt (t : Fin 18) : τ t * (w : Fin 18 → F) t = c * (w : Fin 18 → F) t := by
    have h := congrFun (congrArg Subtype.val hTw) t
    simpa [T, mulτ, LinearMap.restrict_apply] using h
  have hmemV : ∀ l ∈ V, (∀ t ∉ S, l t = 0) ∧ ∑ t, l t * B0 t = 0 := by
    intro l hl
    obtain ⟨b, hb, e, he, rfl⟩ := Submodule.mem_sup.mp hl
    refine ⟨fun t ht => by simp [hBsS b hb t ht, hCsS e he t ht], ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hBsPerp b hb, hCsPerp e he, add_zero]
  obtain ⟨hwS, hwP⟩ := hmemV w w.2
  obtain ⟨t0, ht0⟩ : ∃ t0, (w : Fin 18 → F) t0 ≠ 0 := by
    by_contra! h
    exact hw.2 (Subtype.ext (funext h))
  have ht0S : t0 ∈ S := by
    by_contra h
    exact ht0 (hwS t0 h)
  have hc0 : τ t0 = c := mul_right_cancel₀ ht0 (hpt t0)
  have hvt : ∀ t, t ≠ t0 → (w : Fin 18 → F) t = 0 := by
    intro t ht
    by_cases htS : t ∈ S
    · have hz : (τ t - c) * (w : Fin 18 → F) t = 0 := by linear_combination hpt t
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd (hτ htS ht0S (by rw [hc0]; linear_combination h)) ht
      · exact h
    · exact hwS t htS
  have hsum : ∑ t, (w : Fin 18 → F) t * B0 t = (w : Fin 18 → F) t0 * B0 t0 :=
    Finset.sum_eq_single t0 (fun t _ ht => by rw [hvt t ht, zero_mul]) (by simp)
  rw [hsum] at hwP
  exact mul_ne_zero ht0 (hB0 t0 ht0S) hwP

end SixWiseFlat

end OctonionRank
