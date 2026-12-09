import OctonionRank.LowerBound.ReducibleCircuitRadical
import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem zorn_evaluated_term_sum
    {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F) :
    zorn x y = ∑ i, (dot (d.a i) x * dot (d.b i) y) • d.c i := by
  rw [← eval_zornTensor,d.eval_eq]
  funext j
  simp [Finset.sum_apply]

theorem zorn_pencil_opposing_kernels_contract_zero [Infinite F]
    {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (p z : Vec 8 F) (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hz0 : zornNorm z = 0) (hpz : zornPolar p z = 0)
    (K : Finset (Fin r)) (hP : activeLabels d p ⊆ K) (hZ : activeLabels d z ⊆ K)
    (x y w : Vec 8 F) (hy : y ∈ labelKernel d.b K) (hw : w ∈ labelKernel d.c K) :
    dot (zorn x y) w = 0 := by
  have hKernels (x : Vec 8 F) (hX : activeLabels d x ⊆ K) : zorn x y = 0 := by
    rw [zorn_evaluated_term_sum d]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ K
    · rw [(mem_labelKernel _ _ _).mp hy i hi,mul_zero,zero_smul]
    · have h : i ∉ activeLabels d x := fun h => hi (hX h)
      have he : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using h
      rw [he,zero_mul,zero_smul]
  have hOutput (x y : Vec 8 F) (hX : activeLabels d x ⊆ K) : dot (zorn x y) w = 0 := by
    rw [show dot (zorn x y) w = dot w (zorn x y) by simp only [dot,mul_comm]]
    change dotLinear w (zorn x y) = 0
    rw [zorn_evaluated_term_sum d,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    by_cases hi : i ∈ K
    · have h : dotLinear w (d.c i) = 0 := by
        change dot w (d.c i) = 0
        simpa only [dot,mul_comm] using (mem_labelKernel _ _ _).mp hw i hi
      rw [h,smul_zero]
    · have h : i ∉ activeLabels d x := fun h => hi (hX h)
      have he : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using h
      rw [he,zero_mul,zero_smul]
  have hRight : y ∈ zornCommonRightKernel p z := ⟨hKernels p hP,hKernels z hZ⟩
  have hPair : zornPencilImage p z ≤ (dotLinear w).ker := by
    apply sup_le
    · rintro _ ⟨v,rfl⟩
      change dot w (zorn p v) = 0
      simpa only [dot,mul_comm] using hOutput p v hP
    · rintro _ ⟨v,rfl⟩
      change dot w (zorn z v) = 0
      simpa only [dot,mul_comm] using hOutput z v hZ
  have hProduct := (zorn_null_pencil_geometry hp hSep hp0 hz0 hpz).2.2
  rw [← hProduct] at hPair
  have h : dot w (zorn x y) = 0 := hPair (Submodule.subset_span ⟨x,y,hRight,rfl⟩)
  simpa only [dot,mul_comm] using h

theorem finrank_orthogonal_ranges_add_le_card
    {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    (B : X →ₗ[F] (ι → F)) (C : Y →ₗ[F] (ι → F))
    (hB : Function.Injective B) (hC : Function.Injective C)
    (h : ∀ x y, ∑ i, B x i * C y i = 0) : finrank F X + finrank F Y ≤ Fintype.card ι := by
  let e : (ι → F) ≃ₗ[F] Dual F (ι → F) := termCoordinateDual
  have hE (x y : ι → F) : e x y = ∑ i, x i * y i := by
    let ℓ : (ι → F) →ₗ[F] F := ∑ i, x i • LinearMap.proj i
    have he : e x = ℓ := by
      apply (Pi.basisFun F ι).ext
      intro i
      rw [Pi.basisFun_apply]
      change termCoordinateDual x (Pi.single i 1) = ℓ (Pi.single i 1)
      rw [term_coordinate_dual_at_single]
      simp [ℓ,LinearMap.sum_apply,Pi.single_apply,mul_ite]
    rw [he]
    simp [ℓ,LinearMap.sum_apply]
  let L := e.toLinearMap.comp C
  have hSub : L.range ≤ B.range.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x,rfl⟩
    change e (C y) (B x) = 0
    rw [hE]
    simpa only [mul_comm] using h x y
  have hM := Submodule.finrank_mono hSub
  have hComp : Function.Injective L := e.injective.comp hC
  have hD := Subspace.finrank_add_finrank_dualAnnihilator_eq B.range
  rw [LinearMap.finrank_range_of_inj hComp] at hM
  rw [LinearMap.finrank_range_of_inj hB,Module.finrank_fintype_fun_eq_card] at hD
  omega

theorem zorn_null_pencil_erasure_rank_loss_sum [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p z q w : Vec 8 F) (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hz0 : zornNorm z = 0) (hpz : zornPolar p z = 0)
    (hw : zornNorm w ≠ 0)
    (L A : Finset (Fin 18)) (hL : L.card = 12) (hA : A ⊆ L)
    (hW : activeLabels d w ⊆ L) (hQ : activeLabels d q ⊆ L)
    (hWeights : ∀ i ∈ A, dot (d.a i) q ≠ 0)
    (hSupp : subspaceSupport d.a (zornTangentColumns p z).mulVecLin.range = L \ A) :
    finrank F (labelKernel d.b (L \ A)) + finrank F (labelKernel d.c (L \ A)) = A.card := by
  classical
  let K := L \ A
  let Y := labelKernel d.b K
  let Z := labelKernel d.c K
  let U := (zornTangentColumns p z).mulVecLin.range
  have hCK (x : Vec 8 F) (hx : x ∈ U) : activeLabels d x ⊆ K := by
    intro i hi
    change i ∈ L \ A
    rw [← hSupp]
    exact (mem_subspaceSupport _ _ _).mpr ⟨x,hx,(mem_activeLabels _ _ _).mp hi⟩
  have hpU : p ∈ U := by
    refine ⟨![1,0],?_⟩
    change (zornTangentColumns p z).mulVec ![1,0] = p
    rw [nullPlaneColumns_mulVec]
    simp
  have hzU : z ∈ U := by
    refine ⟨![0,1],?_⟩
    change (zornTangentColumns p z).mulVec ![0,1] = z
    rw [nullPlaneColumns_mulVec]
    simp
  have hKcard : K.card = 12 - A.card := Finset.card_sdiff_of_subset hA |>.trans (by rw [hL])
  have hAcard : A.card ≤ 12 := (Finset.card_le_card hA).trans_eq hL
  have hBd : labelKernel d.b L = ⊥ := by
    have h := (firstSlice_rank_le_active d w).2
    rw [firstSlice_zorn_rank_at_regular hw,inputRows_rank] at h
    have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) d.b hW)
    have hDim := labelKernel_finrank d.b L
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hCd : labelKernel d.c L = ⊥ := by
    have h := (firstSlice_rank_le_active d w).1
    rw [firstSlice_zorn_rank_at_regular hw,outputColumns_rank] at h
    have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) d.c hW)
    have hDim := labelKernel_finrank d.c L
    exact Submodule.finrank_eq_zero.mp (by omega)
  let B : Y →ₗ[F] (A → F) := LinearMap.pi fun i => (dotLinear (d.b i.1)).domRestrict Y
  let C : Z →ₗ[F] (A → F) :=
    LinearMap.pi fun i => dot (d.a i.1) q • (dotLinear (d.c i.1)).domRestrict Z
  have hBi (y : Y) (i : A) : B y i = dot (d.b i.1) y := rfl
  have hCi (y : Z) (i : A) : C y i = dot (d.a i.1) q * dot (d.c i.1) y := rfl
  have hB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro y hy
    apply (Submodule.mem_bot F).mpr
    apply Subtype.ext
    have hM : (y : Vec 8 F) ∈ labelKernel d.b L := by
      apply (mem_labelKernel _ _ _).mpr
      intro i hi
      by_cases he : i ∈ A
      · exact congrFun (show B y = 0 from hy) ⟨i,he⟩
      · exact (mem_labelKernel _ _ _).mp y.2 i (Finset.mem_sdiff.mpr ⟨hi,he⟩)
    rw [hBd] at hM
    exact (Submodule.mem_bot F).mp hM
  have hC : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro y hy
    apply (Submodule.mem_bot F).mpr
    apply Subtype.ext
    have hM : (y : Vec 8 F) ∈ labelKernel d.c L := by
      apply (mem_labelKernel _ _ _).mpr
      intro i hi
      by_cases he : i ∈ A
      · have h : dot (d.a i) q * dot (d.c i) y = 0 := congrFun (show C y = 0 from hy) ⟨i,he⟩
        exact (mul_eq_zero.mp h).resolve_left (hWeights i he)
      · exact (mem_labelKernel _ _ _).mp y.2 i (Finset.mem_sdiff.mpr ⟨hi,he⟩)
    rw [hCd] at hM
    exact (Submodule.mem_bot F).mp hM
  have hOrth (y : Y) (x : Z) : ∑ i, B y i * C x i = 0 := by
    have h := zorn_pencil_opposing_kernels_contract_zero d p z hp hSep hp0 hz0 hpz
      K (hCK p hpU) (hCK z hzU) q y x y.2 x.2
    have h' : dotLinear (x : Vec 8 F) (zorn q y) = 0 := by
      change dot (x : Vec 8 F) (zorn q y) = 0
      simpa only [dot,mul_comm] using h
    rw [zorn_evaluated_term_sum d,map_sum] at h'
    simp only [map_smul] at h'
    change (∑ i, (dot (d.a i) q * dot (d.b i) y) * dot (x : Vec 8 F) (d.c i)) = 0 at h'
    simp only [hBi,hCi]
    rw [Finset.sum_coe_sort A (fun i => dot (d.b i) y * (dot (d.a i) q * dot (d.c i) x))]
    rw [← h']
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (Finset.sum_subset (Finset.subset_univ A) ?_)
    · rw [show dot (d.c i) x = dot (x : Vec 8 F) (d.c i) by simp only [dot,mul_comm]]
      ring
    · intro i _ hi
      by_cases hiL : i ∈ L
      · rw [(mem_labelKernel _ _ _).mp y.2 i (Finset.mem_sdiff.mpr ⟨hiL,hi⟩),mul_zero,zero_mul]
      · have hq : dot (d.a i) q = 0 := by
          by_contra hh
          exact hiL (hQ ((mem_activeLabels _ _ _).mpr hh))
        rw [hq,zero_mul,zero_mul]
  have hUpper := finrank_orthogonal_ranges_add_le_card B C hB hC hOrth
  rw [Fintype.card_coe] at hUpper
  have hU : finrank F U = 2 := by
    let M := zornTangentColumns p z
    have hCol : M.col = ![p,z] := by funext j i; fin_cases j <;> rfl
    have hI : LinearIndependent F M.col := by
      rw [hCol,linearIndependent_fin2]
      refine ⟨(fun he => hSep 0 (by simpa using he)),fun s h => ?_⟩
      change s • z = p at h
      have hs : s ≠ 0 := fun he => hp (by rwa [he,zero_smul,eq_comm] at h)
      apply hSep s⁻¹
      rw [← h,smul_smul,inv_mul_cancel₀ hs,one_smul]
    change finrank F M.mulVecLin.range = _
    rw [Matrix.range_mulVecLin,finrank_span_eq_card hI,Fintype.card_fin]
  obtain ⟨x,hx,hK⟩ := exists_pencil_input_realizing_support d.a U hU
  change activeLabels d x = subspaceSupport d.a U at hK
  rw [hSupp] at hK
  change activeLabels d x = K at hK
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hK
    have hEmpty : activeLabels d (0 : Vec 8 F) = ∅ := by ext i; simp [mem_activeLabels,dot]
    rw [hEmpty] at hK
    have h8 := zorn_two_subspace_support_lower d U hU.ge
    rw [hSupp] at h8
    change 8 ≤ K.card at h8
    rw [← hK,Finset.card_empty] at h8
    omega
  have hxN : zornNorm x = 0 := by
    obtain ⟨s,rfl⟩ := hx
    change zornNorm ((zornTangentColumns p z).mulVec s) = 0
    rw [nullPlaneColumns_mulVec,zornNorm_add,zornNorm_smul,zornNorm_smul,hp0,hz0,
      zornPolar_smul_left,zornPolar_smul_right,hpz]
    ring
  have hSyl := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx0 hxN,hK,inputRows_rank,outputColumns_rank,hKcard] at hSyl
  have hY := labelKernel_finrank d.b K
  have hZ := labelKernel_finrank d.c K
  change finrank F Y + finrank F Z = A.card
  change finrank F Y + _ = _ at hY
  change finrank F Z + _ = _ at hZ
  omega

end OctonionRank
