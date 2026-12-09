import OctonionRank.LowerBound.ConicOpposingColumns
import OctonionRank.LowerBound.SixLabelCircuit

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem labelSpan_reindex_map {ι κ V : Type*} [AddCommGroup V] [Module F V]
    (u : κ → V) (e : ι ↪ κ) (A : Finset ι) :
    labelSpan (F := F) (fun i => u (e i)) A = labelSpan (F := F) u (A.map e) := by
  unfold labelSpan
  rw [Finset.coe_map, Set.image_image]

theorem conic_term_output_surjective
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (z : Vec 8 F) (hz : zornNorm z ≠ 0) (hEzero : ∀ i ∈ E, dot (d.a i) z = 0) :
    Function.Surjective (conicTermOutput d (Finset.univ \ E)) := by
  classical
  let L := Finset.univ \ E
  let D := termDiagonal (fun i : L => dot (d.a i.1) z)
  have hMap : (conicTermOutput d L).comp (D.comp (conicTermInput d L)) = zornLeft z :=
    conic_local_factorization d L z (fun i hi => hEzero i (by simpa [L] using hi))
  intro y
  obtain ⟨u,hu⟩ := (zornLeftEquiv z hz).surjective y
  exact ⟨D (conicTermInput d L u),(LinearMap.congr_fun hMap u).trans hu⟩

theorem conic_output_gale_rank_after_cut
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (Csurj : Function.Surjective (conicTermOutput d L)) (A : Finset L) :
    finrank F (labelSpan (F := F) (fun i : L => d.c i.1) (Finset.univ \ A)) + A.card =
      8 + finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) := by
  classical
  let C := conicTermOutput d L
  let P := termProjection (F := F) A
  have hSurj : Function.Surjective P := by
    intro u
    refine ⟨termEmbedding A u, ?_⟩
    funext a
    change termEmbedding A u a.1 = u a
    rw [termEmbedding_apply,dite_eq_left a.2]
  have hcut := rank_after_coordinate_cut C P hSurj
  have hDim : finrank F C.range = 8 := by
    rw [LinearMap.range_eq_top.mpr Csurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hRC : (P.domRestrict C.ker).range = C.ker.map P := by
    ext u
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2,hx⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
  have hCol : (fun i : L => C (Pi.single i 1)) = fun i => d.c i.1 :=
    funext (output_term_column_at_single d L)
  rw [range_coordinate_cut_eq_labelSpan C A,hCol,finrank_fintype_fun_eq_card,Fintype.card_coe,hDim,hRC] at hcut
  rwa [finrank_conic_output_gale_rows]

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_quartic_conic_gale_row_ranks
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) (ht : (conicZeroLabels d E p q z t).card = 4) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) = 2 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) = 2 := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let x := zornConicParameter p q z t
  have h8 : (activeLabels d x).card = 8 := by
    rw [conic_active_count_eq d E p q z hEzero t,hE,ht]
  have hx := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 t
  have ho := (zorn_null_eight_label_exact_ranks d x hx.1 hx.2.1 h8).2
  rw [outputColumns_rank, conic_active_labels_eq_map d E p q z hEzero t,
    ← labelSpan_reindex_map] at ho
  have hSurj := conic_term_output_surjective d E z (by simp [hz]) (fun i hi => (hEzero i hi).2.2)
  have h := conic_output_gale_rank_after_cut d L hSurj A
  have hSum := zorn_conic_gale_row_rank_sum d p q z hp hq hpq hpz hqz hz E hE hEzero t
  change finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) +
    finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) = A.card at hSum
  change finrank F (labelSpan (F := F) (fun i : L => d.c i.1) (Finset.univ \ A)) = 6 at ho
  change A.card = 4 at ht
  change finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) = 2 ∧
    finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) = 2
  exact ⟨by omega, by omega⟩

omit [IsAlgClosed F] in
theorem zorn_conic_nonempty_zero_sets_unique
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (s t : Option F) (hst : s ≠ t) (hs : (conicZeroLabels d E p q z s).Nonempty) :
    conicZeroLabels d E p q z s ≠ conicZeroLabels d E p q z t := by
  classical
  intro hEqual
  let x := zornConicParameter p q z s
  let y := zornConicParameter p q z t
  let A := activeLabels d x
  have hParam := zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz
  obtain ⟨hx,hQx,_⟩ := hParam.1 s
  have hQy := (hParam.1 t).2.1
  have hQ : zornNorm (x + y) ≠ 0 := by
    change zornNorm (zornConicParameter p q z s + zornConicParameter p q z t) ≠ 0
    rw [zornNorm_add,hQx,hQy,zero_add,zero_add]
    exact hParam.2 s t hst
  have hAy : activeLabels d y = A := by
    change activeLabels d (zornConicParameter p q z t) =
      activeLabels d (zornConicParameter p q z s)
    rw [conic_active_labels_eq_map d E p q z hEzero,
      conic_active_labels_eq_map d E p q z hEzero,hEqual]
  have hSub : activeLabels d (x + y) ⊆ A := by
    intro i hi
    by_contra h
    have hx0 : dot (d.a i) x = 0 := by simpa only [A,mem_activeLabels,not_not] using h
    have hy0 : dot (d.a i) y = 0 := by
      have he : i ∉ activeLabels d y := hAy.symm ▸ h
      simpa only [mem_activeLabels,not_not] using he
    apply (mem_activeLabels _ _ _).mp hi
    change dotLinear (d.a i) (x+y) = 0
    rw [map_add]
    change dot (d.a i) x + dot (d.a i) y = 0
    rw [hx0,hy0,zero_add]
  have hRanks := firstSlice_rank_le_active d (x+y)
  rw [firstSlice_zorn_rank_at_regular hQ,outputColumns_rank,inputRows_rank] at hRanks
  have hb := hRanks.2.trans (Submodule.finrank_mono (labelSpan_mono (F := F) d.b hSub))
  have hc := hRanks.1.trans (Submodule.finrank_mono (labelSpan_mono (F := F) d.c hSub))
  have hNull := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hQx,outputColumns_rank,inputRows_rank] at hNull
  have hCard : A.card ≤ 11 := by
    have h := conic_active_count_eq d E p q z hEzero s
    have hpos := Finset.card_pos.mpr hs
    change A.card = _ at h
    omega
  change finrank F (labelSpan (F := F) d.c A) + finrank F (labelSpan (F := F) d.b A) ≤
    4 + A.card at hNull
  omega

theorem zorn_conic_actual_gale_rows_nonzero
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18))
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0) :
    let L := Finset.univ \ E
    ∀ i : L, conicInputGaleRow d L i ≠ 0 ∧ conicOutputGaleRow d L i ≠ 0 := by
  dsimp only
  let L := Finset.univ \ E
  let B := conicTermInput d L
  let C := conicTermOutput d L
  intro i
  obtain ⟨hi,ho⟩ := zorn_conic_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero i
  constructor
  · intro h
    apply hi
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := B.range)]
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have he := LinearMap.congr_fun h ⟨φ,hφ⟩
    exact he
  · intro h
    obtain ⟨w,hw,hiw⟩ := ho
    exact hiw (LinearMap.congr_fun h (⟨w,hw⟩ : C.ker))

omit [CharP F 2] [IsAlgClosed F] in
theorem linearIndependent_labelSpan_card {ι V : Type*} [AddCommGroup V] [Module F V]
    (v : ι → V) (S : Finset ι) :
    LinearIndependent F (fun i : S => v i.1) ↔ S.card = finrank F (labelSpan (F := F) v S) := by
  have hSet : Set.range (fun i : S => v i.1) = v '' (S : Set ι) := by
    ext w
    exact ⟨fun ⟨i,hi⟩ => ⟨i.1,i.2,hi⟩,fun ⟨i,hi,hw⟩ => ⟨⟨i,hi⟩,hw⟩⟩
  rw [linearIndependent_iff_card_eq_finrank_span,hSet,Fintype.card_coe,labelSpan]
  rfl

theorem independent_six_labels_in_singular_kernel_support {r : ℕ}
    (v : Fin r → Vec 8 F) (S : Finset (Fin r))
    (hS : finrank F (labelSpan (F := F) v S) = 6)
    (hSing : TotallySingular (labelKernel v S))
    (hFive : ∀ I : Finset (Fin r), I.card = 5 → finrank F (labelSpan (F := F) v I) = 5)
    (hSmooth : ∀ I : Finset (Fin r), ZornSixLabelCircuit v I →
      ∀ x ∈ labelKernel v I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel v I, zornPolar x y ≠ 0)
    (T : Finset (Fin r)) (hT : T ⊆ S) (hCard : T.card = 6) :
    LinearIndependent F (fun i : T => v i.1) := by
  classical
  rw [linearIndependent_labelSpan_card,hCard]
  have hDel (i : Fin r) (hi : i ∈ T) : finrank F (labelSpan (F := F) v (T.erase i)) = 5 :=
    hFive _ (by rw [Finset.card_erase_of_mem hi,hCard])
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hLo := Submodule.finrank_mono (labelSpan_mono (F := F) v (Finset.erase_subset i T))
  rw [hDel i hi] at hLo
  have hHi := Submodule.finrank_mono (labelSpan_mono (F := F) v hT)
  rw [hS] at hHi
  by_contra h
  have hRank : finrank F (labelSpan (F := F) v T) = 5 := by omega
  have hK := labelKernel_finrank v T
  have hKS := labelKernel_finrank v S
  have hSub : labelKernel v S ≤ labelKernel v T := by
    intro x hx
    apply (mem_labelKernel _ _ _).mpr
    exact fun j hj => (mem_labelKernel _ _ _).mp hx j (hT hj)
  have hNo := zorn_smooth_three_contains_no_singular_plane (labelKernel v T) (labelKernel v S)
    (by omega) (hSmooth T ⟨hCard,hRank,hDel⟩) hSub hSing
  omega

omit [CharP F 2] [IsAlgClosed F] in
theorem term_coordinate_dual_eq_dot {n : ℕ} (x : Vec n F) :
    termCoordinateDual x = dotLinear x := by
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply,term_coordinate_dual_at_single]
  change x i = dot x (Pi.single i 1)
  simp [dot,Pi.single_apply,mul_ite]

theorem zorn_quartic_conic_gale_projected_pairs
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) (ht : (conicZeroLabels d E p q z t).card = 4)
    (hSixB : ∀ D : Finset (Fin 18), D ⊆ activeLabels d (zornConicParameter p q z t) → D.card = 6 →
      LinearIndependent F (fun i : D => d.b i.1))
    (hSixC : ∀ D : Finset (Fin 18), D ⊆ activeLabels d (zornConicParameter p q z t) → D.card = 6 →
      LinearIndependent F (fun i : D => d.c i.1)) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    ∀ i j : L, i ∉ A → j ∉ A → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F)
        (fun k => (labelSpan (F := F) (conicInputGaleRow d L) A).mkQ (conicInputGaleRow d L k)) {i,j}) ∧
      2 ≤ finrank F (labelSpan (F := F)
        (fun k => (labelSpan (F := F) (conicOutputGaleRow d L) A).mkQ (conicOutputGaleRow d L k)) {i,j}) := by
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let S := activeLabels d (zornConicParameter p q z t)
  let e : L ↪ Fin 18 := Function.Embedding.subtype _
  change A.card = 4 at ht
  have hL : L.card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hS : S = (Finset.univ \ A).map e := conic_active_labels_eq_map d E p q z hEzero t
  have h8 : S.card = 8 := by
    rw [hS,Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
      Fintype.card_coe,hL,ht]
  have hx := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 t
  obtain ⟨hB,hC⟩ := zorn_null_eight_label_exact_ranks d (zornConicParameter p q z t) hx.1 hx.2.1 h8
  change (inputRows d S).rank = 6 at hB
  change (outputColumns d S).rank = 6 at hC
  rw [inputRows_rank,hS,← labelSpan_reindex_map] at hB
  rw [outputColumns_rank,hS,← labelSpan_reindex_map] at hC
  let φ : Vec 8 F ≃ₗ[F] Dual F (Vec 8 F) := termCoordinateDual
  have hφ (x : Vec 8 F) : φ x = dotLinear x := term_coordinate_dual_eq_dot x
  have hBR : finrank F (labelSpan (F := F) (fun k : L => dotLinear (d.b k.1)) (Finset.univ \ A)) = 6 := by
    have hMap := (Submodule.equivMapOfInjective φ.toLinearMap φ.injective
      (labelSpan (F := F) (fun k : L => d.b k.1) (Finset.univ \ A))).finrank_eq
    rw [map_labelSpan] at hMap
    have he : (fun k : L => φ.toLinearMap (d.b k.1)) = fun k => dotLinear (d.b k.1) :=
      funext (fun k => hφ (d.b k.1))
    rw [he] at hMap
    exact hMap.symm.trans hB
  have hCR : finrank F (labelSpan (F := F) (fun k : L => conicTermOutput d L (Pi.single k 1)) (Finset.univ \ A)) = 6 := by
    have he : (fun k : L => conicTermOutput d L (Pi.single k 1)) = fun k => d.c k.1 :=
      funext (output_term_column_at_single d L)
    rw [he]
    exact hC
  have hRel (v : Fin 18 → Vec 8 F)
      (h : ∀ D : Finset (Fin 18), D ⊆ S → D.card = 6 → LinearIndependent F (fun i : D => v i.1))
      (D : Finset L) (hSub : D ⊆ Finset.univ \ A) (hD : D.card = 6) :
      LinearIndependent F (fun k : D => v k.1.1) := by
    have hSub' : D.map e ⊆ S := hS.symm ▸ Finset.map_subset_map.mpr hSub
    have hD' : (D.map e).card = 6 := (Finset.card_map e).trans hD
    have h' := h (D.map e) hSub' hD'
    rw [linearIndependent_labelSpan_card, ← labelSpan_reindex_map, Finset.card_map] at h'
    exact (linearIndependent_labelSpan_card (fun k : L => v k.1) D).mpr h'
  intro i j hi hj hij
  constructor
  · apply conic_input_gale_projected_pairs d L hL A ht hBR _ i j hi hj hij
    intro D hSub hD
    have h := (hRel d.b hSixB D hSub hD).map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)
    have he : φ.toLinearMap ∘ (fun k : D => d.b k.1.1) = fun k => dotLinear (d.b k.1.1) :=
      funext (fun k => hφ (d.b k.1.1))
    rwa [he] at h
  · have hL' : Fintype.card L = 12 := by rwa [Fintype.card_coe]
    refine gale_projected_pairs_of_six_independent_columns (conicTermOutput d L) hL' A ht hCR
      (fun D hSub hD => ?_) i j hi hj hij
    have he : (fun k : D => conicTermOutput d L (Pi.single k.1 1)) = fun k => d.c k.1.1 :=
      funext (fun k => output_term_column_at_single d L k.1)
    rw [he]
    exact hRel d.c hSixC D hSub hD

omit [CharP F 2] [IsAlgClosed F] in
theorem conic_term_input_injective
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (z : Vec 8 F) (hz : zornNorm z ≠ 0) (hEzero : ∀ i ∈ E, dot (d.a i) z = 0) :
    Function.Injective (conicTermInput d (Finset.univ \ E)) := by
  classical
  let L := Finset.univ \ E
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let H := termDiagonal (fun i : L => dot (d.a i.1) z)
  have hMap : C.comp (H.comp B) = zornLeft z :=
    conic_local_factorization d L z (fun i hi => hEzero i (by simpa [L] using hi))
  intro u v he
  apply (zornLeftEquiv z hz).injective
  exact (LinearMap.congr_fun hMap u).symm.trans
    ((congrArg (fun x => C (H x)) he).trans (LinearMap.congr_fun hMap v))

omit [CharP F 2] [IsAlgClosed F] in
theorem conic_input_gale_rank_after_cut
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (hInj : Function.Injective (conicTermInput d L)) (A : Finset L) :
    finrank F (labelSpan (F := F) (fun i : L => d.b i.1) (Finset.univ \ A)) + A.card =
      8 + finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) := by
  classical
  let D := inputTermColumns d L
  have hSurj : Function.Surjective D := input_term_columns_surjective d L hInj
  let P := termProjection (F := F) A
  have hP : Function.Surjective P := by
    intro w
    refine ⟨termEmbedding A w,?_⟩
    funext i
    change termEmbedding A w i.1 = w i
    rw [termEmbedding_apply,dite_eq_left i.2]
  have hRange : finrank F D.range = 8 := by
    rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Subspace.dual_finrank_eq,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hTerm : (fun i : L => D (Pi.single i 1)) = fun i => termCoordinateDual (d.b i.1) :=
    funext fun i => (input_term_column_at_single d L i).trans (term_coordinate_dual_eq_dot _).symm
  have hCol : finrank F (labelSpan (F := F) (fun i : L => D (Pi.single i 1)) (Finset.univ \ A)) =
      finrank F (labelSpan (F := F) (fun i : L => d.b i.1) (Finset.univ \ A)) := by
    let φ : Vec 8 F ≃ₗ[F] Dual F (Vec 8 F) := termCoordinateDual
    rw [hTerm]
    change finrank F (labelSpan (F := F) (fun i : L => φ.toLinearMap (d.b i.1)) (Finset.univ \ A)) = _
    rw [← map_labelSpan]
    exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.symm
  have hCut := rank_after_coordinate_cut D P hP
  rw [range_coordinate_cut_eq_labelSpan D A,hRange,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,
    ← finrank_input_gale_rows_eq_coordinate_cut_rank d L A,hCol] at hCut
  exact hCut

theorem zorn_conic_four_gale_rows_rank_at_least_two
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : E.card = 6) (z : Vec 8 F) (hz : zornNorm z ≠ 0)
    (hEzero : ∀ i ∈ E, dot (d.a i) z = 0)
    (A : Finset ↥(Finset.univ \ E)) (hA : A.card = 4) :
    let L := Finset.univ \ E
    2 ≤ finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) ∧
      2 ≤ finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let V := Finset.univ \ A
  let e : L ↪ Fin 18 := Function.Embedding.subtype _
  let S := V.map e
  have hL : L.card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hS : S.card = 8 := by
    rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
      Fintype.card_coe,hL,hA]
  obtain ⟨hB,hC⟩ := zorn_opposing_eight_label_ranks d S hS.ge
  change 6 ≤ finrank F (labelSpan (F := F) d.b (V.map e)) at hB
  change 6 ≤ finrank F (labelSpan (F := F) d.c (V.map e)) at hC
  rw [← labelSpan_reindex_map] at hB hC
  change 6 ≤ finrank F (labelSpan (F := F) (fun i : L => d.b i.1) V) at hB
  change 6 ≤ finrank F (labelSpan (F := F) (fun i : L => d.c i.1) V) at hC
  have hOut := conic_output_gale_rank_after_cut d L (conic_term_output_surjective d E z hz hEzero) A
  have hInput := conic_input_gale_rank_after_cut d L (conic_term_input_injective d E z hz hEzero) A
  change finrank F (labelSpan (F := F) (fun i : L => d.b i.1) V) + A.card =
    8 + finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) at hInput
  change finrank F (labelSpan (F := F) (fun i : L => d.c i.1) V) + A.card =
    8 + finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A) at hOut
  change 2 ≤ finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) ∧
    2 ≤ finrank F (labelSpan (F := F) (conicOutputGaleRow d L) A)
  exact ⟨by omega,by omega⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_conic_full_gale_row_ranks
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : E.card = 6) (z : Vec 8 F) (hz : zornNorm z ≠ 0)
    (hEzero : ∀ i ∈ E, dot (d.a i) z = 0) :
    let L := Finset.univ \ E
    finrank F (labelSpan (F := F) (conicInputGaleRow d L) Finset.univ) = 4 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d L) Finset.univ) = 4 := by
  classical
  let L := Finset.univ \ E
  have hL : Fintype.card L = 12 := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ E),
      Finset.card_univ,Fintype.card_fin,hE]
  have hB := conic_input_gale_rank_after_cut d L (conic_term_input_injective d E z hz hEzero) Finset.univ
  have hC := conic_output_gale_rank_after_cut d L (conic_term_output_surjective d E z hz hEzero) Finset.univ
  have hZero (v : L → Vec 8 F) : finrank F (labelSpan (F := F) v (Finset.univ \ Finset.univ)) = 0 := by
    rw [Finset.sdiff_self,labelSpan,Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot]
  rw [hZero,Finset.card_univ,hL,zero_add] at hB hC
  change finrank F (labelSpan (F := F) (conicInputGaleRow d L) Finset.univ) = 4 ∧
    finrank F (labelSpan (F := F) (conicOutputGaleRow d L) Finset.univ) = 4
  exact ⟨by omega,by omega⟩

end OctonionRank
