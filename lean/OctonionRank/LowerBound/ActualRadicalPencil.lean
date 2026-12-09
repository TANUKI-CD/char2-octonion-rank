import OctonionRank.LowerBound.ActualTermPolynomial
import OctonionRank.LowerBound.CompletedGalePencil
import OctonionRank.LowerBound.GaleCornerCoordinates
import OctonionRank.LowerBound.ClearedGaleJets

namespace OctonionRank

open Polynomial Matrix Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem zorn_local_slice_frames
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (hL : L.card = 12) (w : Vec 8 F) (hw : zornNorm w ≠ 0)
    (hOutside : ∀ i ∉ L, dot (d.a i) w = 0) :
    ∃ (O : Matrix (Fin 8 ⊕ Fin 4) L F) (O' : Matrix L (Fin 8 ⊕ Fin 4) F)
      (I : Matrix L (Fin 8 ⊕ Fin 4) F) (I' : Matrix (Fin 8 ⊕ Fin 4) L F),
      O*O' = 1 ∧ O'*O = 1 ∧ I*I' = 1 ∧ I'*I = 1 ∧
        (∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j) ∧
        (∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j) := by
  classical
  let C := conicTermOutput d L
  let B := conicTermInput d L
  let D := termDiagonal fun i : L => dot (d.a i.1) w
  have hFact : zornLeft w = C.comp (D.comp B) := (conic_local_factorization d L w hOutside).symm
  have hB : Function.Injective B := by
    intro x y h
    apply (zornLeftEquiv w hw).injective
    change zornLeft w x = zornLeft w y
    rw [hFact]
    exact congrArg (fun t => C (D t)) h
  have hC : Function.Surjective C := by
    intro x
    obtain ⟨y,hy⟩ := (zornLeftEquiv w hw).surjective x
    refine ⟨D (B y),?_⟩
    change zornLeft w y = x at hy
    exact (LinearMap.congr_fun hFact y).symm.trans hy
  exact gale_twelve_term_completion_matrices _ _
    ((zorn_term_input_matrix_mulVecLin d L).symm ▸ hB)
    ((zorn_term_output_matrix_mulVecLin d L).symm ▸ hC) ((Fintype.card_coe L).trans hL)

theorem zorn_completed_pencil_upper_left
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F)
    (hO : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hI : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x w : Vec 8 F) (hx : ∀ i ∉ L, dot (d.a i) x = 0) (hw : ∀ i ∉ L, dot (d.a i) w = 0) :
    let a : L → F := fun i => dot (d.a i.1) x
    let b : L → F := fun i => dot (d.a i.1) w
    (O.map C * diagonal (polynomialLinearWeights a b) * I.map C).toBlocks₁₁ =
      zornLeftCoordinateMatrix (zornPolynomialPencil x w) := by
  classical
  dsimp only
  have hOutput : O.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) id = zornTermOutputMatrix d L := by
    ext i j
    exact hO i j
  have hInput : I.submatrix id (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) = zornTermInputMatrix d L := by
    ext i j
    exact hI i j
  rw [zorn_local_polynomial_factorization d L x w hx hw]
  let D := diagonal (polynomialLinearWeights (fun i : L => dot (d.a i.1) x)
    (fun i : L => dot (d.a i.1) w))
  change (O.map C * D * I.map C).submatrix Sum.inl Sum.inl = _
  have h₁ := Matrix.submatrix_mul (O.map C * D) (I.map C)
    (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) (id : L → L) Sum.inl Function.bijective_id
  have h₂ := Matrix.submatrix_mul (O.map C) D (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4)
    (id : L → L) (id : L → L) Function.bijective_id
  rw [Matrix.submatrix_id_id] at h₂
  calc
    _ = ((O.map C * D).submatrix Sum.inl id) * ((I.map C).submatrix id Sum.inl) := h₁
    _ = (O.submatrix Sum.inl id).map C * D * (I.submatrix id Sum.inl).map C :=
      congrArg (fun A : Matrix (Fin 8) L F[X] => A * (I.map C).submatrix id Sum.inl) h₂
    _ = _ := by rw [hOutput,hInput]

set_option maxHeartbeats 700000 in
theorem zorn_completed_radical_pencil
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 12)
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (O' : Matrix L (Fin 8 ⊕ Fin 4) F)
    (I : Matrix L (Fin 8 ⊕ Fin 4) F) (I' : Matrix (Fin 8 ⊕ Fin 4) L F)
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
    let U (i : L) := Matrix.of (fun j k : Fin 4 => I' (Sum.inr j) i * O' i (Sum.inr k))
    let P := O.map C * diagonal (polynomialLinearWeights a b) * I.map C
    let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
    let M := (X^2 * C (zornNorm w)) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
    let R := polynomialMatrixCoeff M 0
    let T := polynomialMatrixCoeff M 1
    let G := polynomialComparisonNumerator S a b U
    let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
    let K₂ := ∑ i ∈ S, (b i ^ 2 / a i ^ 3) • U i
    let k := (Finset.univ \ S).card
    R*K₂*R - T*K₀*T = zornNorm w • R ∧
      M.det.natTrailingDegree = k ∧ G.det.natTrailingDegree = 8-k ∧
      finrank F K₀.mulVecLin.range + 4 = finrank F R.mulVecLin.range + k := by
  classical
  dsimp only
  let a : L → F := fun i => dot (d.a i.1) x
  let b : L → F := fun i => dot (d.a i.1) w
  let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
  let U (i : L) := Matrix.of (fun j k : Fin 4 => I' (Sum.inr j) i * O' i (Sum.inr k))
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
  have hCard : Fintype.card ((Fin 8) ⊕ Fin 4) = Fintype.card L := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,hL]
  have hSlice := zorn_completed_pencil_upper_left d L O I hOut hIn x w hLocalX hLocalW
  dsimp only at hSlice
  have hOrd := zorn_null_radical_polynomial_determinant_order x w hx hx0 hPolar hw
  have hNonzero : (zornLeftCoordinateMatrix (zornPolynomialPencil x w)).det ≠ 0 := by
    intro h
    rw [h,natTrailingDegree_zero] at hOrd
    omega
  obtain ⟨hLH,hHL⟩ := zorn_null_radical_polynomial_inverse x w hx0 hPolar
  have hSc : (X^2 * C (zornNorm w)) • (1 : Matrix (Fin 8) (Fin 8) F[X]) =
      Matrix.scalar (Fin 8) (X^2 * C (zornNorm w)) := by
    rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]
  rw [← hSc] at hLH hHL
  have hModel := completed_gale_pencil_radical (zornNorm w) hw (Fintype.card_fin 4)
    (Fintype.equivOfCardEq hCard) O O' I I' hO hO' hI hI' S a b hActive hInactive hExc H
    (by dsimp only; rw [hSlice]; exact ⟨hLH,hHL,hNonzero,hOrd⟩)
  dsimp only at hModel
  obtain ⟨hMG,hGM,hMOrd,hGOrd,hRank⟩ := hModel
  let den := polynomialRegularDenominator S a b
  have hDen : den.coeff 0 ≠ 0 := by
    rw [polynomial_regular_denominator_constant]
    exact Finset.prod_ne_zero_iff.mpr hActive
  obtain ⟨h₀,h₁,h₂⟩ := polynomial_comparison_numerator_first_three_coeffs S a b U hActive
  have hSand := cleared_gale_inverse_sandwich _ _ den hDen (zornNorm w) hGM hMG _ _ _ h₀ h₁ h₂
  have hEval (A : Matrix (Fin 4) (Fin 4) F[X]) : A.map (Polynomial.eval 0) = polynomialMatrixCoeff A 0 := by
    apply Matrix.ext
    intro i j
    exact (Polynomial.coeff_zero_eq_eval_zero (A i j)).symm
  have hRange (K : Matrix (Fin 4) (Fin 4) F) : (den.coeff 0 • K).mulVecLin.range = K.mulVecLin.range := by
    change (Matrix.toLin' (den.coeff 0 • K)).range = (Matrix.toLin' K).range
    rw [map_smul,LinearMap.range_smul _ _ hDen]
  change finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range) + 4 =
    finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) + k at hRank
  have hCoeff : polynomialMatrixCoeff G 0 = den.coeff 0 • K₀ := h₀
  rw [hEval G,hEval M,hCoeff,hRange] at hRank
  exact ⟨hSand,hMOrd,hGOrd,hRank⟩

end OctonionRank
