import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OctonionRank

open Module
open scoped BigOperators

variable {F X Y ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Module.Finite F Y]

def sumRangeSynthesis (A : ι → X →ₗ[F] Y) : ((i : ι) → (A i).range) →ₗ[F] Y :=
  ∑ i, (A i).range.subtype.comp (LinearMap.proj i)

omit [DecidableEq ι] [Module.Finite F Y] in
theorem sum_range_synthesis_apply (A : ι → X →ₗ[F] Y) (x : (i : ι) → (A i).range) :
    sumRangeSynthesis A x = ∑ i, (x i).1 := by
  unfold sumRangeSynthesis
  rw [LinearMap.sum_apply]
  rfl

omit [DecidableEq ι] [Module.Finite F Y] in
theorem sum_range_synthesis_surjective
    (K : X ≃ₗ[F] Y) (A : ι → X →ₗ[F] Y)
    (hK : ∀ x, K x = ∑ i, A i x) : Function.Surjective (sumRangeSynthesis A) := by
  intro y
  let x := K.symm y
  refine ⟨fun i => ⟨A i x,⟨x,rfl⟩⟩,?_⟩
  rw [sum_range_synthesis_apply, ← hK]
  exact K.apply_symm_apply y

omit [DecidableEq ι] in
theorem finrank_le_sum_ranges_of_sum_equiv
    (K : X ≃ₗ[F] Y) (A : ι → X →ₗ[F] Y)
    (hK : ∀ x, K x = ∑ i, A i x) : finrank F Y ≤ ∑ i, finrank F (A i).range := by
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_surjective (sum_range_synthesis_surjective K A hK)

/-- If the column spaces exhaust the dimension, the inverse maps each
column space into the common kernel of all other summands. -/
theorem inverse_kills_cross_labels_of_exact_rank_sum
    (K : X ≃ₗ[F] Y) (A : ι → X →ₗ[F] Y)
    (hK : ∀ x, K x = ∑ i, A i x)
    (hRank : ∑ i, finrank F (A i).range ≤ finrank F Y)
    (i j : ι) (hij : i ≠ j) (y : Y) (hy : y ∈ (A j).range) :
    A i (K.symm y) = 0 := by
  let T := (i : ι) → (A i).range
  let C : T →ₗ[F] Y := sumRangeSynthesis A
  let B : X →ₗ[F] T := LinearMap.pi fun i =>
    (A i).codRestrict (A i).range (fun x => ⟨x,rfl⟩)
  have hC (x : T) : C x = ∑ i, (x i).1 := sum_range_synthesis_apply A x
  have hCB (x : X) : C (B x) = K x := by
    rw [hC,hK]
    rfl
  have hSurj : Function.Surjective C := sum_range_synthesis_surjective K A hK
  have hDimT : finrank F T ≤ finrank F Y := by
    change finrank F ((i : ι) → (A i).range) ≤ _
    rw [Module.finrank_pi_fintype]
    exact hRank
  have hDim : finrank F T = finrank F Y := le_antisymm hDimT (LinearMap.finrank_le_finrank_of_surjective hSurj)
  have hInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hSurj
  let z : T := Pi.single j (⟨y,hy⟩ : (A j).range)
  have hz : C z = y := by
    rw [hC]
    classical
    rw [Finset.sum_eq_single j]
    · simp [z]
    · intro k _ hk
      simp [z,hk]
    · simp
  have he : B (K.symm y) = z := hInj ((hCB _).trans ((K.apply_symm_apply y).trans hz.symm))
  have hi := congrArg (fun x : T => (x i).1) he
  change A i (K.symm y) = (z i).1 at hi
  simpa [z,hij] using hi

end OctonionRank
