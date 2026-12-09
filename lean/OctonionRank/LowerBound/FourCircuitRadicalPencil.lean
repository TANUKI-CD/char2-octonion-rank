import OctonionRank.LowerBound.FourCircuitCompletion
import OctonionRank.LowerBound.ActualSchurCoefficients
import OctonionRank.LowerBound.RadicalOpposingRankBounds

/-! The actual completed radical pencil, its first Schur coefficients, and the opposing rank
bounds for a local label set of arbitrary size `8 + h`. These generalize the twelve-label
statements of `ActualRadicalPencil`, `ActualSchurCoefficients`, and `RadicalOpposingRankBounds`. -/

namespace OctonionRank

open Polynomial Matrix Module
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Completed term frames on `8 + h` local labels around a nonnull input. -/
theorem four_circuit_local_slice_frames (h : ℕ)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (hL : L.card = 8 + h) (w : Vec 8 F) (hw : zornNorm w ≠ 0)
    (hOutside : ∀ i ∉ L, dot (d.a i) w = 0) :
    ∃ (O : Matrix (Fin 8 ⊕ Fin h) L F) (O' : Matrix L (Fin 8 ⊕ Fin h) F)
      (I : Matrix L (Fin 8 ⊕ Fin h) F) (I' : Matrix (Fin 8 ⊕ Fin h) L F),
      O*O' = 1 ∧ O'*O = 1 ∧ I*I' = 1 ∧ I'*I = 1 ∧
        (∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j) ∧
        (∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j) := by
  classical
  let C := conicTermOutput d L
  let B := conicTermInput d L
  let D := termDiagonal fun i : L => dot (d.a i.1) w
  have hFact : zornLeft w = C.comp (D.comp B) := (conic_local_factorization d L w hOutside).symm
  have hB : Function.Injective B := by
    intro x y hxy
    apply (zornLeftEquiv w hw).injective
    change zornLeft w x = zornLeft w y
    rw [hFact]
    exact congrArg (fun t => C (D t)) hxy
  have hC : Function.Surjective C := by
    intro x
    obtain ⟨y,hy⟩ := (zornLeftEquiv w hw).surjective x
    refine ⟨D (B y),?_⟩
    change zornLeft w y = x at hy
    exact (LinearMap.congr_fun hFact y).symm.trans hy
  exact four_circuit_term_completion_matrices h _ _
    ((zorn_term_input_matrix_mulVecLin d L).symm ▸ hB)
    ((zorn_term_output_matrix_mulVecLin d L).symm ▸ hC) ((Fintype.card_coe L).trans hL)

/-- The upper-left block of the completed polynomial pencil is the Zorn pencil slice. -/
theorem zorn_completed_pencil_upper_left' {h : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin h) L F) (I : Matrix L (Fin 8 ⊕ Fin h) F)
    (hO : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hI : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x w : Vec 8 F) (hx : ∀ i ∉ L, dot (d.a i) x = 0) (hw : ∀ i ∉ L, dot (d.a i) w = 0) :
    let a : L → F := fun i => dot (d.a i.1) x
    let b : L → F := fun i => dot (d.a i.1) w
    (O.map C * diagonal (polynomialLinearWeights a b) * I.map C).toBlocks₁₁ =
      zornLeftCoordinateMatrix (zornPolynomialPencil x w) := by
  classical
  dsimp only
  have hOutput : O.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h) id = zornTermOutputMatrix d L := by
    ext i j
    exact hO i j
  have hInput : I.submatrix id (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h) = zornTermInputMatrix d L := by
    ext i j
    exact hI i j
  rw [zorn_local_polynomial_factorization d L x w hx hw]
  let D := diagonal (polynomialLinearWeights (fun i : L => dot (d.a i.1) x)
    (fun i : L => dot (d.a i.1) w))
  change (O.map C * D * I.map C).submatrix Sum.inl Sum.inl = _
  have h₁ := Matrix.submatrix_mul (O.map C * D) (I.map C)
    (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h) (id : L → L) Sum.inl Function.bijective_id
  have h₂ := Matrix.submatrix_mul (O.map C) D (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h)
    (id : L → L) (id : L → L) Function.bijective_id
  rw [Matrix.submatrix_id_id] at h₂
  calc
    _ = ((O.map C * D).submatrix Sum.inl id) * ((I.map C).submatrix id Sum.inl) := h₁
    _ = (O.submatrix Sum.inl id).map C * D * (I.submatrix id Sum.inl).map C :=
      congrArg (fun A : Matrix (Fin 8) L F[X] => A * (I.map C).submatrix id Sum.inl) h₂
    _ = _ := by rw [hOutput,hInput]

set_option maxHeartbeats 700000 in
/-- The completed radical pencil for `8 + h` local labels: the cleared second-order
identity and the rank relation `rank K₀ + 8 = rank R + k + h`. -/
theorem four_circuit_completed_radical_pencil (h : ℕ)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 8 + h)
    (O : Matrix (Fin 8 ⊕ Fin h) L F) (O' : Matrix L (Fin 8 ⊕ Fin h) F)
    (I : Matrix L (Fin 8 ⊕ Fin h) F) (I' : Matrix (Fin 8 ⊕ Fin h) L F)
    (hO : O*O' = 1) (hO' : O'*O = 1) (hI : I*I' = 1) (hI' : I'*I = 1)
    (hOut : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x w : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hw : zornNorm w ≠ 0)
    (hPolar : zornPolar x w = 0)
    (hLocalX : ∀ i ∉ L, dot (d.a i) x = 0) (hLocalW : ∀ i ∉ L, dot (d.a i) w = 0)
    (hSlope : ∀ i : L, dot (d.a i.1) x = 0 → dot (d.a i.1) w ≠ 0) [DecidableEq F]
    (hPair : ∀ (g : (conicTermInput d L).range.dualAnnihilator) (f : (conicTermOutput d L).ker),
      ∑ i ∈ Finset.univ.filter (fun i : L => dot (d.a i.1) x = 0),
        (dot (d.a i.1) w)⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0) :
    let a : L → F := fun i => dot (d.a i.1) x
    let b : L → F := fun i => dot (d.a i.1) w
    let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
    let U (i : L) := Matrix.of (fun j k : Fin h => I' (Sum.inr j) i * O' i (Sum.inr k))
    let P := O.map C * diagonal (polynomialLinearWeights a b) * I.map C
    let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
    let M := (X^2 * C (zornNorm w)) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
    let R := polynomialMatrixCoeff M 0
    let T := polynomialMatrixCoeff M 1
    let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
    let K₂ := ∑ i ∈ S, (b i ^ 2 / a i ^ 3) • U i
    let k := (Finset.univ \ S).card
    R*K₂*R - T*K₀*T = zornNorm w • R ∧
      finrank F K₀.mulVecLin.range + 8 = finrank F R.mulVecLin.range + k + h := by
  classical
  dsimp only
  let a : L → F := fun i => dot (d.a i.1) x
  let b : L → F := fun i => dot (d.a i.1) w
  let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
  let U (i : L) := Matrix.of (fun j k : Fin h => I' (Sum.inr j) i * O' i (Sum.inr k))
  let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
  let P := O.map C * diagonal (polynomialLinearWeights a b) * I.map C
  let M := (X^2 * C (zornNorm w)) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
  let G := polynomialComparisonNumerator S a b U
  let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
  let k := (Finset.univ \ S).card
  have hActive : ∀ i ∈ S, a i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hComplement : Finset.univ \ S = Finset.univ.filter (fun i : L => a i = 0) := by
    ext i
    simp [S]
  have hInactive : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0 := by
    intro i hi
    have ha : a i = 0 := by simpa [S] using hi
    exact ⟨ha,hSlope i ha⟩
  have hExc : ∑ i ∈ Finset.univ \ S, (b i)⁻¹ • U i = 0 := by
    apply gale_corner_weighted_sum_of_pairing (zornTermInputMatrix d L) (zornTermOutputMatrix d L) I I' O O'
      hI' hO hIn hOut
    rw [zorn_term_input_matrix_mulVecLin,zorn_term_output_matrix_mulVecLin,hComplement]
    exact hPair
  have hCard : Fintype.card ((Fin 8) ⊕ Fin h) = Fintype.card L := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,hL]
  have hSlice := zorn_completed_pencil_upper_left' d L O I hOut hIn x w hLocalX hLocalW
  dsimp only at hSlice
  have hOrd := zorn_null_radical_polynomial_determinant_order x w hx hx0 hPolar hw
  have hNonzero : (zornLeftCoordinateMatrix (zornPolynomialPencil x w)).det ≠ 0 := by
    intro he
    rw [he,natTrailingDegree_zero] at hOrd
    omega
  obtain ⟨hLH,hHL⟩ := zorn_null_radical_polynomial_inverse x w hx0 hPolar
  have hSc : (X^2 * C (zornNorm w)) • (1 : Matrix (Fin 8) (Fin 8) F[X]) =
      Matrix.scalar (Fin 8) (X^2 * C (zornNorm w)) := by
    rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]
  rw [← hSc] at hLH hHL
  have hModel := four_circuit_completed_gale_pencil_radical (zornNorm w) hw
    (Fintype.equivOfCardEq hCard) O O' I I' hO hO' hI hI' S a b hActive hInactive hExc H
    (by dsimp only; rw [hSlice]; exact ⟨hLH,hHL,hNonzero,hOrd⟩)
  dsimp only at hModel
  obtain ⟨hMG,hGM,hRank⟩ := hModel
  let den := polynomialRegularDenominator S a b
  have hDen : den.coeff 0 ≠ 0 := by
    rw [polynomial_regular_denominator_constant]
    exact Finset.prod_ne_zero_iff.mpr hActive
  obtain ⟨h₀,h₁,h₂⟩ := polynomial_comparison_numerator_first_three_coeffs S a b U hActive
  have hSand := cleared_gale_inverse_sandwich _ _ den hDen (zornNorm w) hGM hMG _ _ _ h₀ h₁ h₂
  have hEval (A : Matrix (Fin h) (Fin h) F[X]) :
      A.map (Polynomial.eval 0) = polynomialMatrixCoeff A 0 := by
    apply Matrix.ext
    intro i j
    exact (Polynomial.coeff_zero_eq_eval_zero (A i j)).symm
  have hRange (K : Matrix (Fin h) (Fin h) F) :
      (den.coeff 0 • K).mulVecLin.range = K.mulVecLin.range := by
    change (Matrix.toLin' (den.coeff 0 • K)).range = (Matrix.toLin' K).range
    rw [map_smul,LinearMap.range_smul _ _ hDen]
  change finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range) + 8 =
    finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) + k + Fintype.card (Fin h) at hRank
  have hCoeff : polynomialMatrixCoeff G 0 = den.coeff 0 • K₀ := h₀
  rw [hEval G,hEval M,hCoeff,hRange,Fintype.card_fin] at hRank
  exact ⟨hSand,hRank⟩

section Coefficients

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private theorem four_circuit_polynomial_term_pencil_affine {m n : Type*}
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

private def fourCircuitTermCompletionDirection
    (O : Matrix κ ι F) (I : Matrix ι κ F) : (ι → F) →ₗ[F] Matrix κ κ F where
  toFun a := O*diagonal a*I
  map_add' a b := by
    change O * diagonal (fun i => a i + b i) * I = O*diagonal a*I + O*diagonal b*I
    rw [← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' s a := by
    change O * diagonal (s • a) * I = s • (O * diagonal a * I)
    rw [Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

private def fourCircuitBlockDirection {p q : Type*} (r : p → κ) (c : q → κ) :
    Matrix κ κ F →ₗ[F] Matrix p q F where
  toFun A := A.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fourCircuitConjugateLeftCoordinateLinear : Vec 8 F →ₗ[F] Matrix (Fin 8) (Fin 8) F where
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

/-- The constant Schur coefficient is independent of the direction and the linear one is
linear in it, for `8 + h` local labels. -/
theorem four_circuit_completed_radical_schur_coefficients {h : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin h) L F) (I : Matrix L (Fin 8 ⊕ Fin h) F) (x : Vec 8 F) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    let H₀ := zornLeftCoordinateMatrix (zornConjugate x)
    let R := -(P₀.toBlocks₂₁ * H₀ * P₀.toBlocks₁₂)
    ∃ T : Vec 8 F →ₗ[F] Matrix (Fin h) (Fin h) F, ∀ w : Vec 8 F,
      let P := O.map C * diagonal (polynomialLinearWeights
        (fun i : L => dot (d.a i.1) x) (fun i : L => dot (d.a i.1) w)) * I.map C
      let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
      let M := (X^2 * C (zornNorm w)) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
      polynomialMatrixCoeff M 0 = R ∧ polynomialMatrixCoeff M 1 = T w := by
  classical
  dsimp only
  let A : Vec 8 F →ₗ[F] (L → F) := LinearMap.pi fun i => dotLinear (d.a i.1)
  let P := (fourCircuitTermCompletionDirection O I).comp A
  let P₁ := (fourCircuitBlockDirection (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h)
    (Sum.inr : Fin h → Fin 8 ⊕ Fin h)).comp P
  let Q₁ := (fourCircuitBlockDirection (Sum.inr : Fin h → Fin 8 ⊕ Fin h)
    (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h)).comp P
  let H₁ := fourCircuitConjugateLeftCoordinateLinear (F := F)
  exact ⟨affineSchurFirstCoeff (P₁ x) (Q₁ x) (H₁ x) P₁ Q₁ H₁,fun w => by
    let Z := O.map C * diagonal (polynomialLinearWeights
      (fun i : L => dot (d.a i.1) x) (fun i : L => dot (d.a i.1) w)) * I.map C
    have hZ : Z = affinePolynomialMatrix (P x) (P w) := four_circuit_polynomial_term_pencil_affine O I _ _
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

end Coefficients

/-- The lower-left block of the completed evaluation kills the opposing input kernel. -/
theorem four_circuit_completed_lower_left_vanishes_on_input_kernel {h : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin h) L F) (I : Matrix L (Fin 8 ⊕ Fin h) F)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j) (x : Vec 8 F) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    labelKernel d.b (activeLabels d x) ≤ P₀.toBlocks₂₁.mulVecLin.ker := by
  classical
  dsimp only
  let B := zornTermInputMatrix d L
  let D := diagonal (fun i : L => dot (d.a i.1) x)
  have hB : I.submatrix id (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h) = B := by
    ext i j
    exact hIn i j
  have hQ : (O * D * I).toBlocks₂₁ = O.submatrix Sum.inr id * (D * B) := by
    change (O * D * I).submatrix Sum.inr Sum.inl = _
    rw [Matrix.submatrix_mul (O * D) I Sum.inr (id : L → L) Sum.inl Function.bijective_id,
      Matrix.submatrix_mul O D Sum.inr (id : L → L) id Function.bijective_id,
      Matrix.submatrix_id_id,hB,Matrix.mul_assoc]
  have hY := active_kernel_le_weighted_input_kernel d L x
  change labelKernel d.b (activeLabels d x) ≤ (O*D*I).toBlocks₂₁.mulVecLin.ker
  rw [hQ,Matrix.mulVecLin_mul]
  intro y hy
  change (O.submatrix Sum.inr id).mulVecLin ((D*B).mulVecLin y) = 0
  rw [show (D*B).mulVecLin y = 0 from hY hy,map_zero]

/-- The constant Schur numerator at a nonzero null input loses the opposing kernel
dimensions, for `8 + h` local labels. -/
theorem four_circuit_radical_opposing_rank_bounds {h : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin h) L F) (I : Matrix L (Fin 8 ⊕ Fin h) F)
    (hOut : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x : Vec 8 F) (hx : x ≠ 0) (hNull : zornNorm x = 0)
    (hLocal : ∀ i ∉ L, dot (d.a i) x = 0) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    let R := -(P₀.toBlocks₂₁ * zornLeftCoordinateMatrix (zornConjugate x) * P₀.toBlocks₁₂)
    let dB := finrank F (labelKernel d.b (activeLabels d x))
    let dC := finrank F (labelKernel d.c (activeLabels d x))
    let ell := finrank F R.mulVecLin.range
    ell+dB ≤ 4 ∧ ell+dC ≤ 4 := by
  classical
  dsimp only
  let C := zornTermOutputMatrix d L
  let B := zornTermInputMatrix d L
  let D := diagonal (fun i : L => dot (d.a i.1) x)
  let P₀ := O * D * I
  let P := P₀.toBlocks₁₂
  let Q := P₀.toBlocks₂₁
  let H := zornLeftCoordinateMatrix (zornConjugate x)
  let Y := labelKernel d.b (activeLabels d x)
  let W := labelSpan (F := F) d.c (activeLabels d x)
  let R := -(Q*H*P)
  have hC : O.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin h) id = C := by
    ext i j
    exact hOut i j
  have hP : P = C*D*I.submatrix id Sum.inr := by
    change (O * D * I).submatrix Sum.inl Sum.inr = _
    rw [Matrix.submatrix_mul (O * D) I Sum.inl (id : L → L) Sum.inr Function.bijective_id,
      Matrix.submatrix_mul O D Sum.inl (id : L → L) id Function.bijective_id,
      Matrix.submatrix_id_id,hC]
  have hL : zornLeft x = (C*D*B).mulVecLin := by
    rw [← zorn_left_coordinate_matrix_mulVecLin,zorn_local_left_coordinate_matrix d L x hLocal]
  have hY : Y ≤ (D*B).mulVecLin.ker := active_kernel_le_weighted_input_kernel d L x
  have hCY : Y ≤ (zornLeft x).ker := by
    intro y hy
    change zornLeft x y = 0
    rw [hL,Matrix.mul_assoc,Matrix.mulVecLin_mul,LinearMap.comp_apply,
      show (D*B).mulVecLin y = 0 from hY hy,map_zero]
  have hQY : Y ≤ Q.mulVecLin.ker :=
    four_circuit_completed_lower_left_vanishes_on_input_kernel d L O I hIn x
  have hH : H.mulVecLin = zornLeft (zornConjugate x) := zorn_left_coordinate_matrix_mulVecLin _
  have hHK : H.mulVecLin.range = (zornLeft x).ker := by
    rw [hH,zornLeft_ker_eq_range_conjugate hx hNull]
  have hKer : finrank F (zornLeft x).ker = 4 := by
    have hDim := (zornLeft x).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,zornLeft_four_at_null hx hNull] at hDim
    omega
  have hRange : R.mulVecLin.range = (Q*H*P).mulVecLin.range := by
    change (Matrix.toLin' (-(Q*H*P))).range = (Matrix.toLin' (Q*H*P)).range
    rw [map_neg,LinearMap.range_neg]
  have hLeft := finrank_composite_le_subspace_dimension_sub_kernel
    ((H*P).mulVecLin) Q.mulVecLin (zornLeft x).ker Y
    (by rw [Matrix.mulVecLin_mul,← hHK]; exact LinearMap.range_comp_le_range _ _) hCY hQY
  rw [← Matrix.mulVecLin_mul,← Matrix.mul_assoc,← hRange,hKer] at hLeft
  have hW : (C*D).mulVecLin.range ≤ W := weighted_output_range_le_active_span d L x
  have hPX : P.mulVecLin.range ≤ W := by
    rw [hP,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hW
  have hLXH : (zornLeft x).range ≤ H.mulVecLin.ker := by
    rintro _ ⟨y,rfl⟩
    rw [LinearMap.mem_ker,hH]
    change zorn (zornConjugate x) (zorn x y) = 0
    rw [zorn_conjugate_left,hNull,zero_smul]
  have hLX : (zornLeft x).range ≤ W := by
    rw [hL,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hW
  have hRight := finrank_composite_le_subspace_dimension_sub_kernel
    P.mulVecLin H.mulVecLin W (zornLeft x).range hPX hLX hLXH
  rw [← Matrix.mulVecLin_mul,zornLeft_four_at_null hx hNull] at hRight
  have hLe := Matrix.rank_mul_le_right Q (H*P)
  change finrank F (Q*(H*P)).mulVecLin.range ≤ finrank F (H*P).mulVecLin.range at hLe
  rw [← Matrix.mul_assoc,← hRange] at hLe
  have hDim := labelKernel_finrank d.c (activeLabels d x)
  change finrank F (labelKernel d.c (activeLabels d x)) + finrank F W = 8 at hDim
  let dC := finrank F (labelKernel d.c (activeLabels d x))
  have hSecond : finrank F R.mulVecLin.range + dC ≤ 4 := by
    have hBound : finrank F R.mulVecLin.range + 4 ≤ finrank F W :=
      (Nat.add_le_add_right hLe 4).trans hRight
    have hSum : finrank F R.mulVecLin.range + dC + 4 ≤ 8 := by
      calc
        _ = (finrank F R.mulVecLin.range + 4) + dC := by ac_rfl
        _ ≤ finrank F W + dC := Nat.add_le_add_right hBound dC
        _ = 8 := (Nat.add_comm _ _).trans hDim
    omega
  change finrank F R.mulVecLin.range + finrank F Y ≤ 4 ∧
    finrank F R.mulVecLin.range + finrank F (labelKernel d.c (activeLabels d x)) ≤ 4
  exact ⟨hLeft,hSecond⟩

end OctonionRank
