import OctonionRank.LowerBound.CompletedTermPolynomial
import OctonionRank.LowerBound.ClearedRadicalSchur
import OctonionRank.LowerBound.TermDeterminantOrder

namespace OctonionRank

open Polynomial Matrix
open scoped BigOperators

variable {F ι m n : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem polynomial_constant_inverse_product {κ ν : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : Matrix κ ν F) (B : Matrix ν κ F) (h : A*B = 1) : A.map C * B.map C = 1 := by
  rw [← Matrix.map_mul,h,Matrix.map_one C (map_zero C) (map_one C)]

set_option maxHeartbeats 700000 in
theorem completed_gale_pencil_radical
    (r : F) (hr : r ≠ 0) (hN : Fintype.card n = 4) (e : m ⊕ n ≃ ι)
    (O : Matrix (m ⊕ n) ι F) (O' : Matrix ι (m ⊕ n) F)
    (I : Matrix ι (m ⊕ n) F) (I' : Matrix (m ⊕ n) ι F)
    (hO : O*O' = 1) (hO' : O'*O = 1) (hI : I*I' = 1) (hI' : I'*I = 1)
    (S : Finset ι) (a b : ι → F) (hA : ∀ i ∈ S, a i ≠ 0)
    (hZ : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0)
    (hExceptional : ∑ i ∈ Finset.univ \ S, (b i)⁻¹ •
      Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)) = 0)
    (H : Matrix m m F[X])
    (hSlice : let L := (O.map C * diagonal (polynomialLinearWeights a b) * I.map C).toBlocks₁₁
      L*H = (X^2*C r) • 1 ∧ H*L = (X^2*C r) • 1 ∧ L.det ≠ 0 ∧ L.det.natTrailingDegree = 8) :
    let d := polynomialRegularDenominator S a b
    let P := O.map C * diagonal (polynomialLinearWeights a b) * I.map C
    let M := (X^2*C r) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
    let G := polynomialComparisonNumerator S a b
      (fun i => Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)))
    let k := (Finset.univ \ S).card
    M*G = (X^2*(C r*d)) • 1 ∧ G*M = (X^2*(C r*d)) • 1 ∧
      M.det.natTrailingDegree = k ∧ G.det.natTrailingDegree = 8-k ∧
      Module.finrank F ((G.map (eval 0)).mulVecLin.range) + 4 =
        Module.finrank F ((M.map (eval 0)).mulVecLin.range) + k := by
  dsimp only at hSlice ⊢
  let d := polynomialRegularDenominator S a b
  let D := diagonal (polynomialLinearWeights a b)
  let J := diagonal (polynomialExceptionalInverseNumerator S a b)
  let P := O.map C * D * I.map C
  let Q := I'.map C * J * O'.map C
  let G := polynomialComparisonNumerator S a b
    (fun i => Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)))
  let M := (X^2*C r) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
  let k := (Finset.univ \ S).card
  change M*G = (X^2*(C r*d)) • 1 ∧ G*M = (X^2*(C r*d)) • 1 ∧
      M.det.natTrailingDegree = k ∧ G.det.natTrailingDegree = 8-k ∧
      Module.finrank F ((G.map (eval 0)).mulVecLin.range) + 4 =
        Module.finrank F ((M.map (eval 0)).mulVecLin.range) + k
  have hd : d.coeff 0 ≠ 0 := by
    rw [polynomial_regular_denominator_constant]
    exact Finset.prod_ne_zero_iff.mpr hA
  obtain ⟨hDJ,hJD⟩ := polynomial_diagonal_numerator_product S a b hZ
  obtain ⟨hPQ,hQP⟩ := completed_term_inverse_product (O.map C) (O'.map C) (I.map C) (I'.map C)
    (polynomial_constant_inverse_product O O' hO) (polynomial_constant_inverse_product O' O hO')
    (polynomial_constant_inverse_product I I' hI) (polynomial_constant_inverse_product I' I hI')
    D J (X*d) hDJ hJD
  change P*Q = _ at hPQ
  change Q*P = _ at hQP
  have hCorner : Q.toBlocks₂₂ = (X : F[X]) • G := by
    let I₂ := I'.submatrix (Sum.inr : n → m ⊕ n) id
    let O₂ := O'.submatrix id (Sum.inr : n → m ⊕ n)
    have h := polynomial_corner_numerator_from_zero_exceptional_sum I₂ O₂ S a b hExceptional
    change (I'.map C * J * O'.map C).submatrix Sum.inr Sum.inr = _
    calc
      _ = (I'.map C * J).submatrix Sum.inr id * (O'.map C).submatrix id Sum.inr :=
        Matrix.submatrix_mul (I'.map C * J) (O'.map C) Sum.inr id Sum.inr Function.bijective_id
      _ = (I'.map C).submatrix Sum.inr id * J * (O'.map C).submatrix id Sum.inr := by
        have hSub := Matrix.submatrix_mul (I'.map C) J (Sum.inr : n → m ⊕ n)
          (id : ι → ι) (id : ι → ι) Function.bijective_id
        rw [Matrix.submatrix_id_id] at hSub
        exact congrArg (fun A : Matrix n ι F[X] => A * (O'.map C).submatrix id Sum.inr) hSub
      _ = _ := h
  have hQ : fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) = Q := by
    rw [← hCorner,Matrix.fromBlocks_toBlocks]
  have hPQ' : fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ *
      fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) = (X*d) • 1 := by
    rwa [Matrix.fromBlocks_toBlocks,hQ]
  have hQP' : fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) *
      fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ = (X*d) • 1 := by
    rwa [Matrix.fromBlocks_toBlocks,hQ]
  obtain ⟨hLH,hHL,hP0,hPOrd⟩ := hSlice
  obtain ⟨hD0,hDOrd⟩ := polynomial_diagonal_weights_determinant_order a b S hA hZ
  obtain ⟨hPDet,hPDetOrd⟩ := completed_term_polynomial_order e O O' I I' hO hI' D hD0
  change D.det.natTrailingDegree = k at hDOrd
  change P.det.natTrailingDegree = D.det.natTrailingDegree at hPDetOrd
  have hPC : (fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂).det ≠ 0 := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hPDet
  have hOrders := cleared_radical_schur_orders hN P.toBlocks₁₁ H Q.toBlocks₁₁
    P.toBlocks₁₂ Q.toBlocks₁₂ P.toBlocks₂₁ Q.toBlocks₂₁ P.toBlocks₂₂ G r hr d hd
    hLH hHL hPQ' hQP' hP0 hPOrd hPC
  dsimp only at hOrders
  rw [Matrix.fromBlocks_toBlocks,hPDetOrd,hDOrd] at hOrders
  have hR : (X^2*C r)*d = X^2*(C r*d) := mul_assoc _ _ _
  have hMG := scaled_schur_mul_inverse_corner _ _ _ _ _ _ _ _ _ _ _ _ X_ne_zero hHL hPQ'
  have hGM := inverse_corner_mul_scaled_schur _ _ _ _ _ _ _ _ _ _ _ _ X_ne_zero hLH hQP'
  rw [hR] at hMG hGM
  exact ⟨hMG,hGM,hOrders⟩

end OctonionRank
