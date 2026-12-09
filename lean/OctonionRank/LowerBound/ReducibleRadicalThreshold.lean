import OctonionRank.LowerBound.ReducibleRadicalPolarization
import OctonionRank.LowerBound.RadicalOpposingRankBounds
import OctonionRank.LowerBound.RadicalZeroPairing

namespace OctonionRank

open Matrix Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] in
theorem zorn_six_circuit_regular_annihilator_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (w : Vec 8 F) (hw : w ∈ labelKernel d.a E) (hReg : zornNorm w ≠ 0) :
    subspaceSupport d.a (labelKernel d.a E) = Finset.univ \ E := by
  classical
  have hRank := hE.2.1
  have hDim := labelKernel_finrank d.a E
  have hDim3 : finrank F (labelKernel d.a E) = 3 := by omega
  have hCard := hE.1
  apply Finset.eq_of_subset_of_card_le (subspaceSupport_labelKernel_subset d.a E)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hCard]
  have hSupp := zorn_nonnul_subspace_support_lower d (labelKernel d.a E) (by omega) w hw hReg
  omega

omit [CharP F 2] in
theorem zorn_six_circuit_reducible_frame_evaluations
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hReg : zornNorm (p+q) ≠ 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z) :
    (∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0) ∧
    (∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0) := by
  classical
  let W := labelKernel d.a E
  have hSupp := zorn_six_circuit_regular_annihilator_support d E hE (p+q) (W.add_mem hp hq) hReg
  refine ⟨fun i hi => ⟨(mem_labelKernel _ _ _).mp hp i hi,(mem_labelKernel _ _ _).mp hq i hi,
    (mem_labelKernel _ _ _).mp hz i hi⟩,fun i hi => ?_⟩
  by_contra! h
  have hiL : i ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨x,hx,hn⟩ := (mem_subspaceSupport _ _ _).mp (hSupp.symm ▸ hiL)
  obtain ⟨a,b,c,rfl⟩ := hFrame x hx
  apply hn
  change dotLinear (d.a i) (a • p+b • q+c • z) = 0
  simp [map_add,map_smul,show dotLinear (d.a i) p = 0 from h.1,
    show dotLinear (d.a i) q = 0 from h.2.1,show dotLinear (d.a i) z = 0 from h.2.2]

omit [CharP F 2] [IsAlgClosed F] in
private theorem local_nonactive_card
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 12)
    (x : Vec 8 F) (hLocal : ∀ i ∉ L, dot (d.a i) x = 0) [DecidableEq F] :
    let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) x ≠ 0
    (Finset.univ \ S).card + (activeLabels d x).card = 12 := by
  classical
  dsimp only
  let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) x ≠ 0
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  have hS : S.map j = activeLabels d x := by
    ext i
    rw [mem_activeLabels]
    constructor
    · rintro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hu).2
    · intro hi
      have hiL : i ∈ L := by
        by_contra hn
        exact hi (hLocal i hn)
      exact Finset.mem_map.mpr ⟨⟨i,hiL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  rw [← hS,Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,
    Fintype.card_coe,hL]
  have hSub := Finset.card_le_card (Finset.subset_univ S)
  rw [Finset.card_univ,Fintype.card_coe,hL] at hSub
  omega

theorem zorn_reducible_six_circuit_exception_bounds
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z) :
    (activeLabels d z).card ≤ 9 ∧
      ((activeLabels d p ⊆ activeLabels d z ∨ activeLabels d q ⊆ activeLabels d z) →
        (activeLabels d z).card ≤ 8) := by
  classical
  let L := Finset.univ \ E
  let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) z ≠ 0
  let k := (Finset.univ \ S).card
  have hCard := hE.1
  have hL : L.card = 12 := by
    change (Finset.univ \ E).card = 12
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hCard]
  have hpN : p ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hqN : q ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hSepP (s : F) : z ≠ s • p := by
    intro h
    rw [h,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqz
    exact hzN (by rw [h,hqz,zero_smul])
  have hSepQ (s : F) : z ≠ s • q := by
    intro h
    rw [h,zornPolar_smul_right,hpq,mul_one] at hpz
    exact hzN (by rw [h,hpz,zero_smul])
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨hEzero,hNE⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q z hp hq hz hReg hFrame
  have hZero (i : Fin 18) (hi : i ∉ L) :
      dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0 := hEzero i (by simpa [L] using hi)
  have hNotAll (i : Fin 18) (hi : i ∈ L) :
      dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0 := hNE i (Finset.mem_sdiff.mp hi).2
  have hPure (i : Fin 18) (hi : i ∈ L) (h : dot (d.a i) z = 0) :
      dot (d.a i) p = 0 ∨ dot (d.a i) q = 0 :=
    zorn_reducible_radical_exception_is_pure d p q z hp0 hq0 hpq hpz hqz hz0 hzN E hCard hEzero i
      (Finset.mem_sdiff.mp hi).2 h
  have hRegLocal (i : Fin 18) (hi : i ∉ L) : dot (d.a i) (p+q) = 0 := by
    change dotLinear (d.a i) (p+q) = 0
    rw [map_add,show dotLinear (d.a i) p = 0 from (hZero i hi).1,
      show dotLinear (d.a i) q = 0 from (hZero i hi).2.1,zero_add]
  obtain ⟨O,O',I,I',hO,hO',hI,hI',hOut,hIn⟩ := zorn_local_slice_frames d L hL (p+q) hReg hRegLocal
  obtain ⟨hPolar,hOrder⟩ := zorn_reducible_radical_schur_polarization d L hL O O' I I'
    hO hO' hI hI' hOut hIn p q z hpN hqN hzN hSepP hSepQ hp0 hq0 hz0 hpq hpz hqz hZero hNotAll hPure
  have hAtZ (i : Fin 18) (hi : i ∉ L) : dot (d.a i) z = 0 := (hZero i hi).2.2
  obtain ⟨hLeft,hRight⟩ := zorn_radical_opposing_rank_bounds d L O I hOut hIn z hzN hz0 hAtZ
  have hK : k + (activeLabels d z).card = 12 := local_nonactive_card d L hL z hAtZ
  have hLoss' := firstSlice_active_rank_lower d z
  rw [firstSlice_zorn_rank_at_null hzN hz0,inputRows_rank,outputColumns_rank] at hLoss'
  have hDimB := labelKernel_finrank d.b (activeLabels d z)
  have hDimC := labelKernel_finrank d.c (activeLabels d z)
  have hLoss : k ≤ finrank F (labelKernel d.b (activeLabels d z)) +
      finrank F (labelKernel d.c (activeLabels d z)) := by omega
  have hThreshold := (reducible_radical_rank_count_of_opposing_bounds _ _ _ _ _ hLoss hLeft hRight hOrder hPolar).1
  refine ⟨by omega,fun hMono => ?_⟩
  have hCon (y : Vec 8 F) (hy : y ∈ labelKernel d.b (activeLabels d z))
      (t : Vec 8 F) (ht : t ∈ labelKernel d.c (activeLabels d z)) (w : Vec 8 F) : dot t (zorn w y) = 0 := by
    rcases hMono with hMono | hMono
    · have h := zorn_pencil_opposing_kernels_contract_zero d p z hpN hSepP hp0 hz0 hpz
        (activeLabels d z) hMono (fun _ h => h) w y t hy ht
      simpa only [dot,mul_comm] using h
    · have h := zorn_pencil_opposing_kernels_contract_zero d q z hqN hSepQ hq0 hz0 hqz
        (activeLabels d z) hMono (fun _ h => h) w y t hy ht
      simpa only [dot,mul_comm] using h
  have hStrong := zorn_radical_rank_bound_of_zero_opposing_pairing d L O I I' hI hOut hIn z hzN hz0 hAtZ hCon
  have hCount (k u ell dB dC : ℕ) (h : k ≤ dB+dC) (hR : ell+dB+dC ≤ 4)
      (hO : u+4 = ell+k) (hP : ell ≤ 2*u) : 4 ≤ k := by omega
  have hk := hCount _ _ _ _ _ hLoss hStrong hOrder hPolar
  omega

theorem zorn_reducible_six_circuit_exception_threshold
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z) :
    (activeLabels d z).card ≤ 9 :=
  (zorn_reducible_six_circuit_exception_bounds d E hE p q z hp hq hz hzN hp0 hq0 hz0 hpq hpz hqz hFrame).1

end OctonionRank
