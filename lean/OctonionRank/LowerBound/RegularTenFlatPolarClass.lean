import OctonionRank.LowerBound.RegularTenFlatPolarSquareFinal

/-! Polar classification of one side with independent dyads. Either every label is a square, or the polar span is
three-dimensional and every nonsquare polar plane contains a common vector, or the polar
span is four-dimensional with an irreducible Pfaffian. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Congruence by an invertible matrix as a linear map. -/
def congrLin (Z : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun M := Z * M * Z.transpose
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp

theorem congrLin_injective {Z : Matrix (Fin 4) (Fin 4) F} (hZ : IsUnit Z) :
    Function.Injective (congrLin Z) := by
  intro M N h
  have hd := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hdt : IsUnit Z.transpose.det := by rw [Matrix.det_transpose]; exact hd
  have h' : Z⁻¹ * (Z * M * Z.transpose) * (Z.transpose)⁻¹ =
      Z⁻¹ * (Z * N * Z.transpose) * (Z.transpose)⁻¹ := by
    change Z⁻¹ * congrLin Z M * (Z.transpose)⁻¹ = Z⁻¹ * congrLin Z N * (Z.transpose)⁻¹
    rw [h]
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul] at h'
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one] using h'

namespace RegularSide

variable (s : RegularSide F)

theorem congr_polarPart [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z) (t : Fin 10) :
    polarPart ((s.congr Z hZ).dyad t) = congrLin Z (polarPart (s.dyad t)) := by
  rw [s.congr_dyad Z hZ, polarPart_congr]; rfl

theorem congr_polarSpan_finrank [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z) :
    finrank F (s.congr Z hZ).polarSpan = finrank F s.polarSpan := by
  have : (s.congr Z hZ).polarSpan = s.polarSpan.map (congrLin Z) := by
    rw [polarSpan, polarSpan, Submodule.map_span, ← Set.range_comp]
    rw [show (fun t => polarPart ((s.congr Z hZ).dyad t)) =
      congrLin Z ∘ fun t => polarPart (s.dyad t) from funext (s.congr_polarPart Z hZ)]
  rw [this]
  exact (Submodule.equivMapOfInjective _ (congrLin_injective hZ) _).finrank_eq.symm

theorem congr_linearIndependent_of [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (h : LinearIndependent F s.dyad) : LinearIndependent F (s.congr Z hZ).dyad := by
  have hEq : (s.congr Z hZ).dyad = congrLin Z ∘ s.dyad := funext (s.congr_dyad Z hZ)
  rw [hEq]
  exact h.map' _ (LinearMap.ker_eq_bot.mpr (congrLin_injective hZ))

theorem congr_polarPart_eq_zero_iff [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (t : Fin 10) : polarPart ((s.congr Z hZ).dyad t) = 0 ↔ polarPart (s.dyad t) = 0 := by
  rw [congr_polarPart]
  constructor
  · intro h; exact congrLin_injective hZ (h.trans (map_zero _).symm)
  · intro h; rw [h, map_zero]

theorem polarSpan_le_alt [CharP F 2] : s.polarSpan ≤ altSubmodule F := by
  rw [polarSpan, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact polarPart_dyadMatrix_isAlt _ _

open Classical in
/-- Polar classification of a side with independent dyads. -/
theorem polar_classification [CharP F 2] [IsAlgClosed F] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) :
    (∀ t, polarPart (s.dyad t) = 0) ∨
    (finrank F s.polarSpan = 3 ∧ ∃ a : Vec 4 F, a ≠ 0 ∧
      ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}) ∨
    (finrank F s.polarSpan = 4 ∧ ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
      ¬ ∀ M ∈ s.polarSpan, altPf M = l₁ M * l₂ M) := by
  by_cases hall : ∀ t, polarPart (s.dyad t) = 0
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨t₁, ht₁⟩ := hall
  have hSq : (Finset.univ.filter fun t => ¬ PairIndependent (s.x t) (s.y t)).card ≤ 3 := by
    by_contra hc
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (Finset.univ.filter
      fun t => ¬ PairIndependent (s.x t) (s.y t)).card by omega)
    exact ht₁ (s.all_square_of_four S hSc (fun t ht =>
      (not_pairIndependent_iff_polarPart (hx t)).mp (Finset.mem_filter.mp (hS ht)).2) t₁)
  have h4 := s.finrank_polarSpan_le_four hind
  by_cases hU4 : finrank F s.polarSpan = 4
  · right
    refine ⟨hU4, fun l₁ l₂ hpf => ?_⟩
    have hdec (t : Fin 10) : l₁ (polarPart (s.dyad t)) * l₂ (polarPart (s.dyad t)) = 0 := by
      rw [← hpf _ (Submodule.subset_span ⟨t, rfl⟩)]
      exact altPf_polarPart_dyad _ _
    have hnot (l : Matrix (Fin 4) (Fin 4) F →ₗ[F] F) (hl : ∀ M ∈ s.polarSpan, altPf M = l₁ M * l₂ M)
        (hl0 : l = l₁ ∨ l = l₂) : ∃ t, polarPart (s.dyad t) ∉ LinearMap.ker l := by
      by_contra! h0
      have hle : s.polarSpan ≤ LinearMap.ker l := by
        rw [polarSpan, Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact h0 t
      have hz : ∀ M ∈ s.polarSpan, altPf M = 0 := by
        intro M hM
        rw [hl M hM]
        rcases hl0 with rfl | rfl
        · rw [show l M = 0 from hle hM, zero_mul]
        · rw [show l M = 0 from hle hM, mul_zero]
      have := finrank_le_three_of_altPf_zero s.polarSpan s.polarSpan_le_alt hz
      omega
    obtain ⟨u₁, hu₁⟩ := hnot l₁ hpf (Or.inl rfl)
    obtain ⟨u₂, hu₂⟩ := hnot l₂ hpf (Or.inr rfl)
    apply s.polar_two_subspaces_false (LinearMap.ker l₁) (LinearMap.ker l₂) _ u₁ hu₁ u₂ hu₂
    intro t
    rcases mul_eq_zero.mp (hdec t) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hle3 : finrank F s.polarSpan ≤ 3 := by omega
  let P : Fin 10 → Submodule F (Vec 4 F) := fun t => Submodule.span F {s.x t, s.y t}
  let N := Finset.univ.filter fun t => PairIndependent (s.x t) (s.y t)
  have hPdim (t : Fin 10) (ht : t ∈ N) : finrank F (P t) = 2 := by
    have hind2 : LinearIndependent F ![s.x t, s.y t] := by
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
    have := finrank_span_eq_card hind2
    rw [Matrix.range_cons_cons_empty] at this
    simpa using this
  by_cases hcomp : ∃ a ∈ N, ∃ b ∈ N, P a ⊓ P b = ⊥
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := hcomp
    have hsup : finrank F ↥(P a ⊔ P b) = 4 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (P a) (P b)
      rw [hab, finrank_bot, hPdim a ha, hPdim b hb] at this
      omega
    have hv : LinearIndependent F ![s.x a, s.y a, s.x b, s.y b] := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      have hr : Set.range ![s.x a, s.y a, s.x b, s.y b] = {s.x a, s.y a} ∪ {s.x b, s.y b} := by
        ext w; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
      change 4 = finrank F (Submodule.span F (Set.range ![s.x a, s.y a, s.x b, s.y b]))
      rw [hr, Submodule.span_union]
      exact hsup.symm
    obtain ⟨Z, hZ, hZv⟩ := exists_matrix_to_standard hv
    let s' := s.congr Z hZ
    have hle3' : finrank F s'.polarSpan ≤ 3 := by rw [s.congr_polarSpan_finrank]; exact hle3
    obtain ⟨h3', -⟩ := s'.complementary_canonical_structure hle3' a b (hZv 0) (hZv 1) (hZv 2) (hZv 3)
    exact s'.complementary_three_false (s.congr_linearIndependent_of Z hZ hind)
      (s.congr_x_ne_zero Z hZ hx) (s.congr_y_ne_zero Z hZ hy) a b (hZv 0) (hZv 1) (hZv 2) (hZv 3) h3'
  push_neg at hcomp
  rcases planes_concurrent_or_coplanar P N hPdim (fun i hi j hj => hcomp i hi j hj) with
    ⟨a, ha0, haP⟩ | ⟨H, hH, hHP⟩
  · by_cases h3 : finrank F s.polarSpan = 3
    · left
      exact ⟨h3, a, ha0, fun t ht => haP t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
    · exfalso
      obtain ⟨Z, hZ, hZa⟩ := exists_matrix_first_standard ha0
      let s' := s.congr Z hZ
      have hx' := s.congr_x_ne_zero Z hZ hx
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
      have hSq' : (Finset.univ.filter fun t => ¬ PairIndependent (s'.x t) (s'.y t)).card ≤ 3 := by
        convert hSq using 3 with t
        rw [not_pairIndependent_iff_polarPart (hx' t), not_pairIndependent_iff_polarPart (hx t)]
        exact s.congr_polarPart_eq_zero_iff Z hZ t
      apply s'.conc_low_false_of_card hx' hSq' hproj
      rw [← s'.finrank_polarSpan_firstRow hpol, s.congr_polarSpan_finrank]
      omega
  · exfalso
    obtain ⟨l, hl, hlH⟩ := exists_dot_orthogonal H (by omega)
    apply s.coplanar_false_of_card hx hSq hl
    intro t ht
    have htN : t ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact ⟨hlH _ (hHP t htN (Submodule.subset_span (by simp))),
      hlH _ (hHP t htN (Submodule.subset_span (by simp)))⟩

end RegularSide

end OctonionRank
