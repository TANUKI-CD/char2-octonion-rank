import OctonionRank.LowerBound.ActualRadicalPencil
import OctonionRank.LowerBound.SchurAffineCoefficients

namespace OctonionRank

open Polynomial Matrix

variable {F ι m n κ : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private theorem polynomial_term_pencil_affine
    (O : Matrix m ι F) (I : Matrix ι n F) (a b : ι → F) :
    O.map C * diagonal (polynomialLinearWeights a b) * I.map C =
      affinePolynomialMatrix (O*diagonal a*I) (O*diagonal b*I) := by
  have h : diagonal (polynomialLinearWeights a b) =
      (diagonal a).map C + (X : F[X]) • (diagonal b).map C := by
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;> simp [polynomialLinearWeights,e,Matrix.smul_apply,smul_eq_mul]
  rw [h,affinePolynomialMatrix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.map_mul]

private def termCompletionDirection
    (O : Matrix κ ι F) (I : Matrix ι κ F) : (ι → F) →ₗ[F] Matrix κ κ F where
  toFun a := O*diagonal a*I
  map_add' a b := by
    change O * diagonal (fun i => a i + b i) * I = O*diagonal a*I + O*diagonal b*I
    rw [← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' s a := by
    change O * diagonal (s • a) * I = s • (O * diagonal a * I)
    rw [Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

private def blockDirection {p q : Type*} (r : p → κ) (c : q → κ) :
    Matrix κ κ F →ₗ[F] Matrix p q F where
  toFun A := A.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def zornConjugateLeftCoordinateLinear : Vec 8 F →ₗ[F] Matrix (Fin 8) (Fin 8) F where
  toFun w := zornLeftCoordinateMatrix (zornConjugate w)
  map_add' x y := by
    apply Matrix.ext
    intro i j
    change zorn (zornConjugateLinear (x+y)) (Pi.single j 1) i =
      zorn (zornConjugateLinear x) (Pi.single j 1) i + zorn (zornConjugateLinear y) (Pi.single j 1) i
    rw [map_add,zorn_add_left]
    rfl
  map_smul' s x := by
    apply Matrix.ext
    intro i j
    change zorn (zornConjugateLinear (s • x)) (Pi.single j 1) i =
      s * zorn (zornConjugateLinear x) (Pi.single j 1) i
    rw [map_smul,zorn_smul_left]
    rfl

theorem zorn_completed_radical_schur_coefficients
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F) (x : Vec 8 F) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    let H₀ := zornLeftCoordinateMatrix (zornConjugate x)
    let R := -(P₀.toBlocks₂₁ * H₀ * P₀.toBlocks₁₂)
    ∃ T : Vec 8 F →ₗ[F] Matrix (Fin 4) (Fin 4) F, ∀ w : Vec 8 F,
      let P := O.map C * diagonal (polynomialLinearWeights
        (fun i : L => dot (d.a i.1) x) (fun i : L => dot (d.a i.1) w)) * I.map C
      let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
      let M := (X^2 * C (zornNorm w)) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
      polynomialMatrixCoeff M 0 = R ∧ polynomialMatrixCoeff M 1 = T w := by
  classical
  dsimp only
  let A : Vec 8 F →ₗ[F] (L → F) := LinearMap.pi fun i => dotLinear (d.a i.1)
  let P := (termCompletionDirection O I).comp A
  let P₁ := (blockDirection (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) (Sum.inr : Fin 4 → Fin 8 ⊕ Fin 4)).comp P
  let Q₁ := (blockDirection (Sum.inr : Fin 4 → Fin 8 ⊕ Fin 4) (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4)).comp P
  let H₁ := zornConjugateLeftCoordinateLinear (F := F)
  exact ⟨affineSchurFirstCoeff (P₁ x) (Q₁ x) (H₁ x) P₁ Q₁ H₁,fun w => by
    let Z := O.map C * diagonal (polynomialLinearWeights
      (fun i : L => dot (d.a i.1) x) (fun i : L => dot (d.a i.1) w)) * I.map C
    have hZ : Z = affinePolynomialMatrix (P x) (P w) := polynomial_term_pencil_affine O I _ _
    have h₁ : Z.toBlocks₁₂ = affinePolynomialMatrix (P₁ x) (P₁ w) := by rw [hZ]; rfl
    have h₂ : Z.toBlocks₂₁ = affinePolynomialMatrix (Q₁ x) (Q₁ w) := by rw [hZ]; rfl
    have hH : zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w)) =
        affinePolynomialMatrix (H₁ x) (H₁ w) := zorn_left_polynomial_affine_matrix _ _
    change polynomialMatrixCoeff ((X^2*C (zornNorm w)) • Z.toBlocks₂₂ -
      Z.toBlocks₂₁ * zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w)) *
      Z.toBlocks₁₂) 0 = _ ∧ polynomialMatrixCoeff ((X^2*C (zornNorm w)) • Z.toBlocks₂₂ -
      Z.toBlocks₂₁ * zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w)) *
      Z.toBlocks₁₂) 1 = _
    rw [h₁,h₂,hH]
    exact affine_schur_numerator_first_coefficients (P₁ x) (P₁ w) (Q₁ x) (Q₁ w) (H₁ x) (H₁ w)
      Z.toBlocks₂₂ (zornNorm w)⟩

end OctonionRank
