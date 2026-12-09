import OctonionRank.LowerBound.RadicalOpposingRankBounds
import OctonionRank.LowerBound.RadicalShortContractions

namespace OctonionRank

open Matrix Module

variable {F : Type*} [Field F]

private theorem weighted_output_range_eq_active_span
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (x : Vec 8 F)
    (hLocal : ∀ i ∉ L, dot (d.a i) x = 0) :
    (zornTermOutputMatrix d L * diagonal (fun i : L => dot (d.a i.1) x)).mulVecLin.range =
      labelSpan d.c (activeLabels d x) := by
  classical
  apply le_antisymm (weighted_output_range_le_active_span d L x)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have ha := (mem_activeLabels _ _ _).mp hi
  let j : L := ⟨i,by by_contra h; exact ha (hLocal i h)⟩
  refine ⟨Pi.single j ((dot (d.a i) x)⁻¹),?_⟩
  rw [Matrix.mulVecLin_mul,LinearMap.comp_apply]
  change (zornTermOutputMatrix d L) *ᵥ
    (diagonal (fun i : L => dot (d.a i.1) x) *ᵥ Pi.single j ((dot (d.a i) x)⁻¹)) = d.c i
  rw [Matrix.diagonal_mulVec_single,show dot (d.a j.1) x = dot (d.a i) x from rfl,
    mul_inv_cancel₀ ha,Matrix.mulVec_single_one]
  rfl

private theorem mem_labelSpan_of_annihilates_labelKernel {ι : Type*} {n : ℕ}
    (v : ι → Vec n F) (S : Finset ι) (t : Vec n F)
    (h : ∀ z ∈ labelKernel v S, dot z t = 0) : t ∈ labelSpan (F := F) v S := by
  classical
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := labelSpan (F := F) v S)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro f hf
  let z := (termCoordinateDual (F := F) (ι := Fin n)).symm f
  have hDot : dotLinear z = f := by
    rw [← term_coordinate_dual_eq_dot]
    exact LinearEquiv.apply_symm_apply termCoordinateDual f
  have hz : z ∈ labelKernel v S := by
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    rw [Submodule.mem_dualAnnihilator] at hf
    have he := hf _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    rw [← hDot] at he
    change dot z (v i) = 0 at he
    simpa only [dot,mul_comm] using he
  exact hDot ▸ (h z hz : dotLinear z t = 0)

theorem conjugate_image_of_active_span_eq_completed_corner
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F)
    (I' : Matrix (Fin 8 ⊕ Fin 4) L F) (hII' : I*I' = 1)
    (hOut : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x : Vec 8 F) (hx : zornNorm x = 0) (hLocal : ∀ i ∉ L, dot (d.a i) x = 0) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    (labelSpan (F := F) d.c (activeLabels d x)).map (zornLeft (zornConjugate x)) =
      (zornLeftCoordinateMatrix (zornConjugate x) * P₀.toBlocks₁₂).mulVecLin.range := by
  classical
  dsimp only
  let C := zornTermOutputMatrix d L
  let B := zornTermInputMatrix d L
  let D := diagonal (fun i : L => dot (d.a i.1) x)
  let OI := O * D * I
  let P := OI.toBlocks₁₂
  let H := zornLeftCoordinateMatrix (zornConjugate x)
  let W := labelSpan (F := F) d.c (activeLabels d x)
  have hC : O.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) id = C := by
    ext i j
    exact hOut i j
  have hB : I.submatrix id (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) = B := by
    ext i j
    exact hIn i j
  have hTop : OI.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) id = C * D * I := by
    change (O*D*I).submatrix Sum.inl id = _
    rw [Matrix.submatrix_mul (O*D) I Sum.inl (id : L → L) id Function.bijective_id,
      Matrix.submatrix_mul O D Sum.inl (id : L → L) id Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.submatrix_id_id,hC]
  have hLeft : OI.toBlocks₁₁ = zornLeftCoordinateMatrix x := by
    change (O*D*I).submatrix Sum.inl Sum.inl = _
    rw [zorn_local_left_coordinate_matrix d L x hLocal,
      Matrix.submatrix_mul (O*D) I Sum.inl (id : L → L) Sum.inl Function.bijective_id,
      Matrix.submatrix_mul O D Sum.inl (id : L → L) id Function.bijective_id,
      Matrix.submatrix_id_id,hB,hC]
  have hRight : P = C*D*I.submatrix id Sum.inr := by
    change (O*D*I).submatrix Sum.inl Sum.inr = _
    rw [Matrix.submatrix_mul (O*D) I Sum.inl (id : L → L) Sum.inr Function.bijective_id,
      Matrix.submatrix_mul O D Sum.inl (id : L → L) id Function.bijective_id,
      Matrix.submatrix_id_id,hC]
  have hW : (C*D).mulVecLin.range = W := weighted_output_range_eq_active_span d L x hLocal
  have hH : H.mulVecLin = zornLeft (zornConjugate x) := zorn_left_coordinate_matrix_mulVecLin _
  change W.map (zornLeft (zornConjugate x)) = (H*P).mulVecLin.range
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,hH]
  apply le_antisymm ?_ (Submodule.map_mono (show P.mulVecLin.range ≤ W from by
    rw [hRight,Matrix.mulVecLin_mul,← hW]
    exact LinearMap.range_comp_le_range _ _))
  rintro _ ⟨t,ht,rfl⟩
  rw [← hW] at ht
  obtain ⟨a,ha⟩ := ht
  let v := I'.mulVecLin a
  have hv : I.mulVecLin v = a := by
    change I.mulVecLin (I'.mulVecLin a) = a
    rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,hII',Matrix.mulVecLin_one,LinearMap.id_apply]
  have hDecomp : t = zornLeft x (fun i => v (Sum.inl i)) + P.mulVecLin (fun i => v (Sum.inr i)) := by
    calc
      t = (C*D).mulVecLin (I.mulVecLin v) := ((congrArg (C*D).mulVecLin hv).trans ha).symm
      _ = (OI.submatrix (Sum.inl : Fin 8 → Fin 8 ⊕ Fin 4) id).mulVecLin v := by
        simp only [hTop,Matrix.mulVecLin_mul,LinearMap.comp_apply]
      _ = OI.toBlocks₁₁.mulVecLin (fun i => v (Sum.inl i)) + P.mulVecLin (fun i => v (Sum.inr i)) := by
        funext i
        change (∑ j : Fin 8 ⊕ Fin 4, OI (Sum.inl i) j * v j) =
          (∑ j : Fin 8, OI (Sum.inl i) (Sum.inl j) * v (Sum.inl j)) +
            ∑ j : Fin 4, OI (Sum.inl i) (Sum.inr j) * v (Sum.inr j)
        rw [Fintype.sum_sum_type]
      _ = _ := by rw [hLeft,zorn_left_coordinate_matrix_mulVecLin]
  refine ⟨P.mulVecLin (fun i => v (Sum.inr i)),LinearMap.mem_range_self _ _,?_⟩
  rw [hDecomp,map_add]
  have hNull (t : Vec 8 F) : zornLeft (zornConjugate x) (zornLeft x t) = 0 := by
    change zorn (zornConjugate x) (zorn x t) = 0
    rw [zorn_conjugate_left,hx,zero_smul]
  rw [hNull,zero_add]

theorem zorn_radical_rank_bound_of_zero_opposing_pairing
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (I : Matrix L (Fin 8 ⊕ Fin 4) F)
    (I' : Matrix (Fin 8 ⊕ Fin 4) L F) (hII' : I*I' = 1)
    (hOut : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (x : Vec 8 F) (hx0 : x ≠ 0) (hx : zornNorm x = 0) (hLocal : ∀ i ∉ L, dot (d.a i) x = 0)
    (hPair : ∀ y ∈ labelKernel d.b (activeLabels d x), ∀ z ∈ labelKernel d.c (activeLabels d x),
      ∀ w, dot z (zorn w y) = 0) :
    let P₀ := O * diagonal (fun i : L => dot (d.a i.1) x) * I
    let R := -(P₀.toBlocks₂₁ * zornLeftCoordinateMatrix (zornConjugate x) * P₀.toBlocks₁₂)
    let dB := finrank F (labelKernel d.b (activeLabels d x))
    let dC := finrank F (labelKernel d.c (activeLabels d x))
    finrank F R.mulVecLin.range + dB + dC ≤ 4 := by
  classical
  dsimp only
  let A := O * diagonal (fun i : L => dot (d.a i.1) x) * I
  let P := A.toBlocks₁₂
  let Q := A.toBlocks₂₁
  let H := zornLeftCoordinateMatrix (zornConjugate x)
  let Y := labelKernel d.b (activeLabels d x)
  let Z := labelKernel d.c (activeLabels d x)
  let W := labelSpan (F := F) d.c (activeLabels d x)
  let R := -(Q*H*P)
  have hHP : W.map (zornLeft (zornConjugate x)) = (H*P).mulVecLin.range :=
    conjugate_image_of_active_span_eq_completed_corner d L O I I' hII' hOut hIn x hx hLocal
  have hY : Y ≤ (H*P).mulVecLin.range := by
    rw [← hHP]
    intro y hy
    have hyK := zorn_second_active_kernel_in_slice_kernel d x y hy
    rw [zornLeft_ker_eq_range_conjugate hx0 hx] at hyK
    obtain ⟨t,ht⟩ := hyK
    obtain ⟨w,hw⟩ := exists_polar_eq_one hx0
    have hT : t ∈ W := mem_labelSpan_of_annihilates_labelKernel d.c (activeLabels d x) t (fun z hz => by
      have h := zorn_kernel_contraction_at_preimage x y z t ht
        (zorn_output_active_kernel_annihilates_slice d x z hz) w
      rw [hPair y hy z hz w,hw,one_mul] at h
      exact h.symm)
    exact ⟨t,hT,ht⟩
  have hQ : Y ≤ Q.mulVecLin.ker := completed_radical_lower_left_vanishes_on_input_kernel d L O I hIn x
  have hRank := finrank_composite_le_subspace_dimension_sub_kernel
    (H*P).mulVecLin Q.mulVecLin (H*P).mulVecLin.range Y le_rfl hY hQ
  rw [← Matrix.mulVecLin_mul,← Matrix.mul_assoc] at hRank
  have hR : R.mulVecLin.range = (Q*H*P).mulVecLin.range := by
    change (Matrix.toLin' (-(Q*H*P))).range = (Matrix.toLin' (Q*H*P)).range
    rw [map_neg,LinearMap.range_neg]
  rw [← hR] at hRank
  have hWI : (zornLeft x).range ≤ W := by
    have hFact := zorn_local_left_coordinate_matrix d L x hLocal
    rw [← zorn_left_coordinate_matrix_mulVecLin,hFact,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans (weighted_output_range_le_active_span d L x)
  have hWK : (zornLeft x).range ≤ (zornLeft (zornConjugate x)).ker := by
    rintro _ ⟨t,rfl⟩
    change zorn (zornConjugate x) (zorn x t) = 0
    rw [zorn_conjugate_left,hx,zero_smul]
  have hCap := finrank_composite_le_subspace_dimension_sub_kernel W.subtype (zornLeft (zornConjugate x)) W
    (zornLeft x).range (by rw [Submodule.range_subtype]) hWI hWK
  rw [LinearMap.range_comp,Submodule.range_subtype,hHP,zornLeft_four_at_null hx0 hx] at hCap
  have hDim : finrank F Z + finrank F W = 8 := labelKernel_finrank d.c (activeLabels d x)
  have hSum : finrank F R.mulVecLin.range + finrank F Y + finrank F Z + 4 ≤ 8 := by
    calc
      _ = (finrank F R.mulVecLin.range + finrank F Y + 4) + finrank F Z := by ac_rfl
      _ ≤ (finrank F (H*P).mulVecLin.range + 4) + finrank F Z :=
        Nat.add_le_add_right (Nat.add_le_add_right hRank 4) _
      _ ≤ finrank F W + finrank F Z := Nat.add_le_add_right hCap _
      _ = 8 := (Nat.add_comm _ _).trans hDim
  change finrank F R.mulVecLin.range + finrank F Y + finrank F Z ≤ 4
  omega

end OctonionRank
