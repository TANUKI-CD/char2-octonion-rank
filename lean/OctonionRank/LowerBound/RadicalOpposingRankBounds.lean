import OctonionRank.LowerBound.ActualRadicalPencil
import OctonionRank.LowerBound.RadicalSchurApplication

namespace OctonionRank

open Matrix Module

variable {F : Type*} [Field F]

theorem weighted_output_range_le_active_span
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (x : Vec 8 F) :
    (zornTermOutputMatrix d L * diagonal (fun i : L => dot (d.a i.1) x)).mulVecLin.range ≤
      labelSpan d.c (activeLabels d x) := by
  classical
  rintro _ ⟨t,rfl⟩
  rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,zorn_term_output_matrix_mulVecLin,conicTermOutput_apply]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.1 ∈ activeLabels d x
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i.1,hi,rfl⟩
  · have hDot : dot (d.a i.1) x = 0 := by simpa only [mem_activeLabels,not_not] using hi
    have hZero : (diagonal (fun i : L => dot (d.a i.1) x)).mulVecLin t i = 0 := by
      change (diagonal (fun i : L => dot (d.a i.1) x) *ᵥ t) i = 0
      rw [Matrix.mulVec_diagonal,hDot,zero_mul]
    rw [hZero,zero_smul]
    exact Submodule.zero_mem _

theorem active_kernel_le_weighted_input_kernel
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (x : Vec 8 F) :
    labelKernel d.b (activeLabels d x) ≤
      (diagonal (fun i : L => dot (d.a i.1) x) * zornTermInputMatrix d L).mulVecLin.ker := by
  classical
  intro y hy
  rw [Matrix.mulVecLin_mul,zorn_term_input_matrix_mulVecLin]
  apply LinearMap.mem_ker.mpr
  funext i
  change ((diagonal (fun i : L => dot (d.a i.1) x)) *ᵥ conicTermInput d L y) i = 0
  rw [Matrix.mulVec_diagonal]
  by_cases hi : i.1 ∈ activeLabels d x
  · exact mul_eq_zero_of_right _ ((mem_labelKernel _ _ _).mp hy _ hi)
  · exact mul_eq_zero_of_left (by simpa only [mem_activeLabels,not_not] using hi) _

theorem completed_radical_lower_left_vanishes_on_input_kernel
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j) (x : Vec 8 F) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    labelKernel d.b (activeLabels d x) ≤ P₀.toBlocks₂₁.mulVecLin.ker := by
  classical
  dsimp only
  let B := zornTermInputMatrix d L
  let D := diagonal (fun i : L => dot (d.a i.1) x)
  have hB : I.submatrix id (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) = B := by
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

theorem zorn_radical_opposing_rank_bounds
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F)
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
  have hC : O.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) id = C := by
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
  have hQY : Y ≤ Q.mulVecLin.ker := completed_radical_lower_left_vanishes_on_input_kernel d L O I hIn x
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
  have hLX : (zornLeft x).range ≤ W := by
    rw [hL,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hW
  have hLXH : (zornLeft x).range ≤ H.mulVecLin.ker := by
    rintro _ ⟨y,rfl⟩
    rw [LinearMap.mem_ker,hH]
    change zorn (zornConjugate x) (zorn x y) = 0
    rw [zorn_conjugate_left,hNull,zero_smul]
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
