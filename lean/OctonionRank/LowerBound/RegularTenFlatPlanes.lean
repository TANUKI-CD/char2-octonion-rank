import OctonionRank.LowerBound.RegularTenFlatSpan
import OctonionRank.LowerBound.RegularTenFlatDiagonal

/-! Elementary facts about the polar parts `x ⊗ y + y ⊗ x` of dyads on a four-dimensional
space in characteristic two: when they vanish, their support planes, and the
cross-pair functional `M ↦ λᵀ M μ`, which is nonzero on some alternating matrix whenever
`λ, μ` are independent. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Some two-by-two minor of the pair is nonzero. -/
def PairIndependent (u v : Vec 4 F) : Prop := ∃ i j, u i * v j - u j * v i ≠ 0

theorem pairIndependent_of_not_proportional {u v : Vec 4 F} (hu : u ≠ 0)
    (hv : ∀ c : F, v ≠ c • u) : PairIndependent u v := by
  unfold PairIndependent
  by_contra! h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h0
    exact hu (funext h0)
  apply hv (v i / u i)
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h i j

theorem PairIndependent.left_ne_zero {u v : Vec 4 F} (h : PairIndependent u v) : u ≠ 0 := by
  rintro rfl; obtain ⟨i, j, h⟩ := h; simp at h

theorem PairIndependent.right_ne_zero {u v : Vec 4 F} (h : PairIndependent u v) : v ≠ 0 := by
  rintro rfl; obtain ⟨i, j, h⟩ := h; simp at h

theorem PairIndependent.symm {u v : Vec 4 F} (h : PairIndependent u v) : PairIndependent v u := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, fun e => h (by linear_combination -e)⟩

theorem PairIndependent.not_proportional {u v : Vec 4 F} (h : PairIndependent u v) (c : F) :
    v ≠ c • u := by
  rintro rfl
  obtain ⟨i, j, h⟩ := h
  apply h
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Dual vectors of an independent pair. -/
theorem PairIndependent.exists_dual {u v : Vec 4 F} (h : PairIndependent u v) :
    ∃ z : Vec 4 F, dot u z = 1 ∧ dot v z = 0 := by
  obtain ⟨i, j, hΔ⟩ := h
  have hij : i ≠ j := by rintro rfl; simp at hΔ
  refine ⟨Pi.single i (v j / (u i * v j - u j * v i)) +
    Pi.single j (-(v i) / (u i * v j - u j * v i)), ?_, ?_⟩
  · simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring

/-- The dyad matrix. -/
def dyadMatrix (u v : Vec 4 F) : Matrix (Fin 4) (Fin 4) F := fun i j => u i * v j

theorem polarPart_dyadMatrix (u v : Vec 4 F) (i j : Fin 4) :
    RegularSide.polarPart (dyadMatrix u v) i j = u i * v j + u j * v i := rfl

theorem polarPart_dyadMatrix_isAlt [CharP F 2] (u v : Vec 4 F) :
    IsAltMatrix (RegularSide.polarPart (dyadMatrix u v)) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [polarPart_dyadMatrix, CharTwo.add_self_eq_zero]
  · rw [polarPart_dyadMatrix, polarPart_dyadMatrix]; ring

theorem dot_mulVec_polarPart (u v z : Vec 4 F) :
    (RegularSide.polarPart (dyadMatrix u v)).mulVec z = dot v z • u + dot u z • v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, polarPart_dyadMatrix, dot, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A vanishing polar part means proportional factors. -/
theorem proportional_of_polarPart_eq_zero [CharP F 2] {u v : Vec 4 F} (hu : u ≠ 0)
    (h : RegularSide.polarPart (dyadMatrix u v) = 0) : ∃ c : F, v = c • u := by
  by_contra! hc
  obtain ⟨i, j, hΔ⟩ := pairIndependent_of_not_proportional hu hc
  apply hΔ
  have := congrFun (congrFun h i) j
  rw [polarPart_dyadMatrix] at this
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  change u i * v j + u j * v i = 0 at this
  linear_combination this - (u j * v i) * h2

theorem polarPart_ne_zero_of_pairIndependent [CharP F 2] {u v : Vec 4 F}
    (h : PairIndependent u v) : RegularSide.polarPart (dyadMatrix u v) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero h.left_ne_zero h0
  exact h.not_proportional c hc

/-- The two factors of a nonzero polar part lie in the span of the two factors of any
proportional polar part. -/
theorem mem_span_of_polarPart_eq [CharP F 2] {u v e f : Vec 4 F} (c : F)
    (huv : PairIndependent u v)
    (h : RegularSide.polarPart (dyadMatrix u v) = c • RegularSide.polarPart (dyadMatrix e f)) :
    u ∈ Submodule.span F {e, f} ∧ v ∈ Submodule.span F {e, f} := by
  have key (z : Vec 4 F) :
      dot v z • u + dot u z • v = (c * dot f z) • e + (c * dot e z) • f := by
    rw [← dot_mulVec_polarPart, h, Matrix.smul_mulVec, dot_mulVec_polarPart, smul_add,
      smul_smul, smul_smul]
  obtain ⟨z, hz1, hz2⟩ := huv.symm.exists_dual
  obtain ⟨w, hw1, hw2⟩ := huv.exists_dual
  constructor
  · have hk := key z
    rw [hz1, hz2, one_smul, zero_smul, add_zero] at hk
    rw [hk]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · have hk := key w
    rw [hw1, hw2, one_smul, zero_smul, zero_add] at hk
    rw [hk]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- A dyad of two nonzero vectors is not alternating. -/
theorem dyadMatrix_not_alt [CharP F 2] {u v : Vec 4 F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ IsAltMatrix (dyadMatrix u v) := by
  intro hA
  have hP : RegularSide.polarPart (dyadMatrix u v) = 0 := RegularSide.polarPart_alt hA
  obtain ⟨c, rfl⟩ := proportional_of_polarPart_eq_zero hu hP
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h0
    exact hu (funext h0)
  have hc : c ≠ 0 := by rintro rfl; exact hv (by simp)
  have := hA.1 i
  simp only [dyadMatrix, Pi.smul_apply, smul_eq_mul] at this
  exact mul_ne_zero hi (mul_ne_zero hc hi) this

/-- The cross-pair contradiction: independent `λ, μ` with `λ(x_t) μ(y_t) = 0` for all ten
labels contradict the alternating span. -/
theorem RegularSide.cross_pair_false [CharP F 2] (s : RegularSide F) {l m : Vec 4 F}
    (h : PairIndependent l m) (hz : ∀ t, dot l (s.x t) * dot m (s.y t) = 0) : False := by
  obtain ⟨u, hu1, hu2⟩ := h.exists_dual
  obtain ⟨w, hw1, hw2⟩ := h.symm.exists_dual
  let f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F :=
    { toFun := fun M => dot l (M.mulVec m)
      map_add' := fun M N => by simp [Matrix.add_mulVec, dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_mulVec, dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hf : f (RegularSide.polarPart (dyadMatrix u w)) ≠ 0 := by
    change dot l ((RegularSide.polarPart (dyadMatrix u w)).mulVec m) ≠ 0
    rw [dot_mulVec_polarPart]
    have e1 : dot w m = 1 := by rw [dot_comm']; exact hw1
    have e2 : dot u m = 0 := by rw [dot_comm']; exact hu2
    rw [e1, e2, one_smul, zero_smul, add_zero, hu1]
    exact one_ne_zero
  obtain ⟨t, ht⟩ := s.exists_functional_dyad_ne_zero f (polarPart_dyadMatrix_isAlt u w) hf
  apply ht
  change dot l ((dyadMatrix (s.x t) (s.y t)).mulVec m) = 0
  have : dot l ((dyadMatrix (s.x t) (s.y t)).mulVec m) = dot l (s.x t) * dot m (s.y t) := by
    simp only [dot, Matrix.mulVec, dotProduct, dyadMatrix]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact hz t

end OctonionRank
