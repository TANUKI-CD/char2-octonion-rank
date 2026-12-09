import OctonionRank.LowerBound.GradedGaleResidueInjection
import OctonionRank.LowerBound.GradedSingularThreeKernel
import OctonionRank.LowerBound.PoleHilbertBounds
import Mathlib.Data.Nat.Choose.Basic

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F ι κ τ η : Type*} [Field F]
variable [Fintype ι] [Fintype κ] [Fintype η]

noncomputable def homogeneousRowPairing (n d : ℕ) (row : η → homogeneousSubmodule (Fin 3) F d) :
    (η → homogeneousSubmodule (Fin 3) F n) →ₗ[F] homogeneousSubmodule (Fin 3) F (n+d) := by
  let m (i : η) : homogeneousSubmodule (Fin 3) F n →ₗ[F] homogeneousSubmodule (Fin 3) F (n+d) := {
    toFun p := ⟨p.1*(row i).1,p.2.mul (row i).2⟩
    map_add' p q := Subtype.ext (add_mul _ _ _)
    map_smul' s p := Subtype.ext (smul_mul_assoc _ _ _) }
  exact ∑ i, (m i).comp (LinearMap.proj i)

theorem homogeneous_row_pairing_apply (n d : ℕ)
    (row : η → homogeneousSubmodule (Fin 3) F d)
    (p : η → homogeneousSubmodule (Fin 3) F n) :
    (homogeneousRowPairing n d row p).1 = ∑ i, (p i).1*(row i).1 := by
  simp only [homogeneousRowPairing,LinearMap.sum_apply,Submodule.coe_sum]
  rfl

noncomputable def homogeneousRowQuotientDimension (n d : ℕ)
    (row : η → homogeneousSubmodule (Fin 3) F d) : ℕ :=
  finrank F (homogeneousSubmodule (Fin 3) F (n+d) ⧸ (homogeneousRowPairing n d row).range)

theorem homogeneous_row_kernel_dimension_balance (n d : ℕ)
    (row : η → homogeneousSubmodule (Fin 3) F d) :
    homogeneousRowQuotientDimension n d row + Fintype.card η * (n+2).choose 2 =
      (n+d+2).choose 2 + finrank F (homogeneousRowPairing n d row).ker := by
  have hFinite (m : ℕ) : Module.Finite F (homogeneousSubmodule (Fin 3) F m) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F m)
  have := hFinite n
  have := hFinite (n+d)
  let R := homogeneousRowPairing n d row
  have hKer : finrank F R.range + finrank F R.ker = Fintype.card η * (n+2).choose 2 := by
    rw [R.finrank_range_add_finrank_ker,Module.finrank_pi_fintype]
    simp only [ternary_homogeneous_polynomial_dimension,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hQuot := Submodule.finrank_quotient_add_finrank (R.range)
  rw [ternary_homogeneous_polynomial_dimension] at hQuot
  change homogeneousRowQuotientDimension n d row + finrank F R.range = _ at hQuot
  change homogeneousRowQuotientDimension n d row + Fintype.card η * (n+2).choose 2 =
    (n+d+2).choose 2 + finrank F R.ker
  omega

set_option maxHeartbeats 900000 in
theorem graded_gale_hilbert_dimension_balance
    {β γ : Type*} [Fintype β]
    (n d : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (J : Matrix ι η F)
    (row : η → homogeneousSubmodule (Fin 3) F d)
    (hExact : B.mulVecLin.range = G.mulVecLin.ker)
    (hJ : Function.Injective J.mulVecLin)
    (hPrime : ∀ j, Prime (ell j).1)
    (hDistinct : ∀ i j, i ≠ j → ¬ (ell i).1 ∣ (ell j).1)
    (hOutput : ∀ v : η → homogeneousSubmodule (Fin 3) F (n+1),
      coefficientwiseMatrixMap C (coefficientwiseMatrixMap J v) = 0)
    (hClear : ∀ v ∈ (homogeneousRowPairing (n+1) d row).ker, ∀ t : τ,
      (∑ j : κ, (∏ i ∈ Finset.univ.erase j, (ell i).1) *
        ((∑ i : labelGroup g j, G t i.1 • coefficientwiseMatrixMap J v i.1) :
          homogeneousSubmodule (Fin 3) F (n+1)).1) = 0) :
    let D := groupedHomogeneousMultiplication n g ell
    let L := (coefficientwiseMatrixMap C).comp (D.comp (coefficientwiseMatrixMap B))
    homogeneousRowQuotientDimension (n+1) d row + Fintype.card η * (n+3).choose 2 ≤
      (n+1+d+2).choose 2 + finrank F L.ker +
        ∑ j : κ, finrank F (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin.ker * (n+2) := by
  dsimp only
  let H := homogeneousSubmodule (Fin 3) F (n+1)
  have : Module.Finite F H := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  let S := (homogeneousRowPairing (n+1) d row).ker
  let J' := coefficientwiseMatrixMap (M := H) J
  let U := S.map J'
  have hU : finrank F U = finrank F S :=
    (Submodule.equivMapOfInjective J' (coefficientwise_matrix_map_injective J hJ) S).finrank_eq.symm
  have hOutU : U ≤ (coefficientwiseMatrixMap C).ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hOutput v
  have hClearU (v : ι → H) (hv : v ∈ U) (t : τ) :
      (∑ j : κ, (∏ i ∈ Finset.univ.erase j, (ell i).1) *
        ((∑ i : labelGroup g j, G t i.1 • v i.1) : H).1) = 0 := by
    obtain ⟨y,hy,rfl⟩ := hv
    exact hClear y hy t
  have hResidue := graded_gale_residue_dimension_bound n g ell G U hPrime hDistinct hClearU
  have hDivisible := graded_gale_divisibility_kernel_at_most_slice_kernel
    n g ell B C G hExact U hOutU (fun j => (hPrime j).ne_zero) hClearU
  have hBalance := homogeneous_row_kernel_dimension_balance (n+1) d row
  rw [show n+1+2 = n+3 by omega] at hBalance
  change _ + _ = _ + finrank F S at hBalance
  rw [hU] at hResidue
  dsimp only at hDivisible
  omega

end OctonionRank
