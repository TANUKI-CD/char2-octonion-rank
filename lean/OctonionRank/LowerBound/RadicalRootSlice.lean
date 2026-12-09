import OctonionRank.LowerBound.ReduciblePairSupports
import OctonionRank.LowerBound.LabelRootPartition

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

theorem two_separated_labels_raise_rank_by_two
    (v : ι → Vec 8 F) (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (p q : Vec 8 F) (hS : ∀ k ∈ S, dot (v k) p = 0 ∧ dot (v k) q = 0)
    (hip : dot (v i) p ≠ 0) (hiq : dot (v i) q = 0)
    (hjp : dot (v j) p = 0) (hjq : dot (v j) q ≠ 0) :
    finrank F (labelSpan (F := F) v (S ∪ {i,j})) = finrank F (labelSpan (F := F) v S) + 2 := by
  classical
  have hDis : Disjoint S ({i,j} : Finset ι) := by
    apply Finset.disjoint_left.mpr
    intro k hk he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact hi hk
    · obtain rfl := Finset.mem_singleton.mp h
      exact hj hk
  have hEss (k : ι) (hk : k ∈ ({i,j} : Finset ι)) :
      v k ∉ labelSpan (F := F) v ((S ∪ {i,j}).erase k) := by
    rcases Finset.mem_insert.mp hk with he | hk'
    · subst k
      have hKer : labelSpan (F := F) v ((S ∪ {i,j}).erase i) ≤ (dotLinear p).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,hk,rfl⟩
        obtain ⟨hki,hku⟩ := Finset.mem_erase.mp hk
        rcases Finset.mem_union.mp hku with hs | hp
        · change dot p (v k) = 0
          simpa only [dot,mul_comm] using (hS k hs).1
        · rcases Finset.mem_insert.mp hp with he | he
          · exact (hki he).elim
          · have h := Finset.mem_singleton.mp he
            subst k
            change dot p (v j) = 0
            simpa only [dot,mul_comm] using hjp
      intro h
      have h0 : dot p (v i) = 0 := LinearMap.mem_ker.mp (hKer h)
      rw [show dot (v i) p = dot p (v i) by simp only [dot,mul_comm]] at hip
      exact hip h0
    · have he := Finset.mem_singleton.mp hk'
      subst k
      have hKer : labelSpan (F := F) v ((S ∪ {i,j}).erase j) ≤ (dotLinear q).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,hk,rfl⟩
        obtain ⟨hkj,hku⟩ := Finset.mem_erase.mp hk
        rcases Finset.mem_union.mp hku with hs | hp
        · have h := (hS k hs).2
          change dot q (v k) = 0
          simpa only [dot,mul_comm] using h
        · rcases Finset.mem_insert.mp hp with he | he
          · subst k
            change dot q (v i) = 0
            simpa only [dot,mul_comm] using hiq
          · exact (hkj (Finset.mem_singleton.mp he)).elim
      intro h
      have h0 : dot q (v j) = 0 := LinearMap.mem_ker.mp (hKer h)
      rw [show dot (v j) q = dot q (v j) by simp only [dot,mul_comm]] at hjq
      exact hjq h0
  have hRank := finrank_labelSpan_add_essential (F := F) v S {i,j} hDis hEss
  simpa [hij] using hRank

theorem two_group_input_support_at_ratio
    (b : Fin 18 → Vec 8 F) (E₀ E A B : Finset (Fin 18)) (hSub : E₀ ⊆ E)
    (hEA : Disjoint E A) (hAB : Disjoint A B)
    (y z : Vec 8 F) (hy : activeVectorLabels b y = E₀ ∪ A) (hz : activeVectorLabels b z = E ∪ B)
    (t : F) (ht : t ≠ 0) [DecidableEq F] :
    activeVectorLabels b (y - t • z) =
      ((E ∪ A) ∪ B) \ E₀.filter (fun i => dot (b i) y / dot (b i) z = t) := by
  classical
  ext i
  have evalY : dot (b i) y ≠ 0 ↔ i ∈ E₀ ∪ A := (mem_activeVectorLabels _ _ _).symm.trans (by rw [hy])
  have evalZ : dot (b i) z ≠ 0 ↔ i ∈ E ∪ B := (mem_activeVectorLabels _ _ _).symm.trans (by rw [hz])
  have evalDiff : dot (b i) (y-t • z) = dot (b i) y - t*dot (b i) z := by
    change dotLinear (b i) (y-t • z) = _
    rw [map_sub,map_smul]
    rfl
  rw [mem_activeVectorLabels,evalDiff,Finset.mem_sdiff,Finset.mem_filter]
  by_cases hE : i ∈ E
  · have hD : i ∈ (E ∪ A) ∪ B := Finset.mem_union_left _ (Finset.mem_union_left _ hE)
    have hZ : dot (b i) z ≠ 0 := evalZ.mpr (Finset.mem_union_left _ hE)
    by_cases hE₀ : i ∈ E₀
    · simp only [hE₀,hD,true_and,ne_eq,sub_eq_zero,div_eq_iff hZ]
    · have hA : i ∉ A := fun h => Finset.disjoint_left.mp hEA hE h
      have hY : dot (b i) y = 0 := by simpa [hE₀,hA] using not_congr evalY
      simp [hE,hE₀,hY,ht,hZ]
  · have hE₀ : i ∉ E₀ := fun h => hE (hSub h)
    by_cases hA : i ∈ A
    · have hB : i ∉ B := fun h => Finset.disjoint_left.mp hAB hA h
      have hY : dot (b i) y ≠ 0 := evalY.mpr (Finset.mem_union_right _ hA)
      have hZ : dot (b i) z = 0 := by simpa [hE,hB] using not_congr evalZ
      simp [hE,hE₀,hA,hY,hZ]
    · by_cases hB : i ∈ B
      · have hY : dot (b i) y = 0 := by simpa [hE₀,hA] using not_congr evalY
        have hZ : dot (b i) z ≠ 0 := evalZ.mpr (Finset.mem_union_right _ hB)
        simp [hE,hE₀,hB,hY,ht,hZ]
      · have hY : dot (b i) y = 0 := by simpa [hE₀,hA] using not_congr evalY
        have hZ : dot (b i) z = 0 := by simpa [hE,hB] using not_congr evalZ
        simp [hE,hE₀,hA,hB,hY,hZ]

theorem singleton_and_pair_generators_impossible
    (a b : Fin 18 → Vec 8 F) (W : Submodule F (Vec 8 F))
    (E₀ E A B : Finset (Fin 18)) (hE₀ : E₀.card = 3) (hE : E.card = 6)
    (hA : A.card = 1) (hB : B.card = 2) (hSub : E₀ ⊆ E)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (p q : Vec 8 F) (hEzero : ∀ i ∈ E, dot (a i) p = 0 ∧ dot (a i) q = 0)
    (hAeval : ∀ i ∈ A, dot (a i) p ≠ 0 ∧ dot (a i) q = 0)
    (hBeval : ∀ j ∈ B, dot (a j) p = 0 ∧ dot (a j) q ≠ 0)
    (hFive : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) a S) = 5)
    (hAct : ∀ v ∈ W, v ≠ 0 →
      (activeVectorLabels b v).card ≠ 6 ∧ (activeVectorLabels b v).card ≠ 7 ∧
        ((activeVectorLabels b v).card = 8 → finrank F (labelSpan (F := F) a (activeVectorLabels b v)) ≤ 6))
    (y z : Vec 8 F) (hyW : y ∈ W) (hzW : z ∈ W)
    (hy : activeVectorLabels b y = E₀ ∪ A) (hz : activeVectorLabels b z = E ∪ B) : False := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < E₀.card by omega)
  let t := dot (b k) y / dot (b k) z
  have htY : dot (b k) y ≠ 0 := (mem_activeVectorLabels _ _ _).mp (hy.symm ▸ Finset.mem_union_left A hk)
  have htZ : dot (b k) z ≠ 0 := (mem_activeVectorLabels _ _ _).mp (hz.symm ▸ Finset.mem_union_left B (hSub hk))
  have ht : t ≠ 0 := div_ne_zero htY htZ
  let D := (E ∪ A) ∪ B
  let J := E₀.filter (fun i => dot (b i) y / dot (b i) z = t)
  let v := y - t • z
  have hSupp : activeVectorLabels b v = D \ J := two_group_input_support_at_ratio b E₀ E A B hSub hEA hAB y z hy hz t ht
  have hJpos : 0 < J.card := Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  have hJE : J ⊆ E := (Finset.filter_subset _ _).trans hSub
  have hJup : J.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hE₀
  have hJD : J ⊆ D := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ (hJE hi))
  have hD : D.card = 9 := by
    change ((E ∪ A) ∪ B).card = 9
    have hDis : Disjoint (E ∪ A) B := hEB.sup_left hAB
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hEA,hE,hA,hB]
  have hiE : i ∉ E := fun he => Finset.disjoint_left.mp hEA he hi
  have hjE : j ∉ E := fun he => Finset.disjoint_left.mp hEB he hj
  have hij : i ≠ j := fun he => Finset.disjoint_left.mp hAB hi (he.symm ▸ hj)
  have hiv : i ∈ activeVectorLabels b v := by
    rw [hSupp]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hi),fun h => hiE (hJE h)⟩
  have hjv : j ∈ activeVectorLabels b v := by
    rw [hSupp]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hj,fun h => hjE (hJE h)⟩
  have hv : v ≠ 0 := fun h => (mem_activeVectorLabels _ _ _).mp hiv (by simp [h,dot])
  have hvW : v ∈ W := W.sub_mem hyW (W.smul_mem t hzW)
  obtain ⟨hNoSix,hNoSeven,hN8⟩ := hAct v hvW hv
  have hCard : (activeVectorLabels b v).card = 9 - J.card := by
    rw [hSupp,Finset.card_sdiff_of_subset hJD,hD]
  have hJone : J.card = 1 := by omega
  have hEight : (activeVectorLabels b v).card = 8 := by omega
  let S := E \ J
  have hS : S.card = 5 := by
    change (E \ J).card = 5
    rw [Finset.card_sdiff_of_subset hJE,hE,hJone]
  have hSsub : S ∪ {i,j} ⊆ activeVectorLabels b v := by
    apply Finset.union_subset
    · intro i hi
      obtain ⟨hiE,hiJ⟩ := Finset.mem_sdiff.mp hi
      rw [hSupp]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hiE),hiJ⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with he | he
      · exact he.symm ▸ hiv
      · exact (Finset.mem_singleton.mp he).symm ▸ hjv
  have hRank := two_separated_labels_raise_rank_by_two a S i j
    (fun h => hiE (Finset.mem_sdiff.mp h).1) (fun h => hjE (Finset.mem_sdiff.mp h).1) hij p q
    (fun i hi => hEzero i (Finset.mem_sdiff.mp hi).1)
    (hAeval i hi).1 (hAeval i hi).2 (hBeval j hj).1 (hBeval j hj).2
  rw [hFive S hS] at hRank
  have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) a hSsub)
  have hUp := hN8 hEight
  omega

theorem two_pair_root_fibers
    (a b c : Fin 18 → Vec 8 F) (W : Submodule F (Vec 8 F))
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hA : A.card = 2) (hB : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (p q : Vec 8 F) (hEzero : ∀ i ∈ E, dot (a i) p = 0 ∧ dot (a i) q = 0)
    (hAeval : ∀ i ∈ A, dot (a i) p ≠ 0 ∧ dot (a i) q = 0)
    (hBeval : ∀ j ∈ B, dot (a j) p = 0 ∧ dot (a j) q ≠ 0)
    (hFive : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) a S) = 5)
    (hAct : ∀ v ∈ W, v ≠ 0 → let S := activeVectorLabels b v
      8 ≤ S.card ∧ (S.card = 8 → finrank F (labelSpan (F := F) c S) ≤ 6) ∧
        (S.card = 9 → finrank F (labelSpan (F := F) a S) + finrank F (labelSpan (F := F) c S) ≤ 13))
    (y z : Vec 8 F) (hyW : y ∈ W) (hzW : z ∈ W)
    (hy : activeVectorLabels b y = E ∪ A) (hz : activeVectorLabels b z = E ∪ B) [DecidableEq F] :
    let D := (E ∪ A) ∪ B
    let root (i : Fin 18) := dot (b i) y / dot (b i) z
    (7 ≤ finrank F (labelSpan (F := F) c D)) →
    (3 ≤ finrank F (labelSpan (F := F) c (D \ E))) →
    (∀ S ⊆ D, S.card = 8 → 6 ≤ finrank F (labelSpan (F := F) c S)) →
    finrank F (labelSpan (F := F) c D) = 7 ∧
      ∀ t ∈ E.image root, (E.filter (fun i => root i = t)).card = 2 := by
  classical
  dsimp only
  intro hLow hRest hEight
  let D := (E ∪ A) ∪ B
  let root (i : Fin 18) := dot (b i) y / dot (b i) z
  have hED : E ⊆ D := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hD : D.card = 10 := by
    change ((E ∪ A) ∪ B).card = 10
    have hDis : Disjoint (E ∪ A) B := hEB.sup_left hAB
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hEA,hE,hA,hB]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hiE : i ∉ E := fun h => Finset.disjoint_left.mp hEA h hi
  have hjE : j ∉ E := fun h => Finset.disjoint_left.mp hEB h hj
  have hij : i ≠ j := fun he => Finset.disjoint_left.mp hAB hi (he.symm ▸ hj)
  have hAtRoot (t : F) (ht : t ∈ E.image root) :
      (E.filter (fun i => root i = t)).card ≤ 2 ∧
      finrank F (labelSpan (F := F) c (D \ E.filter (fun i => root i = t))) ≤ 6 := by
    obtain ⟨k,hk,hkt⟩ := Finset.mem_image.mp ht
    let J := E.filter fun i => root i = t
    let v := y - t • z
    let S := activeVectorLabels b v
    have htY : dot (b k) y ≠ 0 := (mem_activeVectorLabels _ _ _).mp (hy.symm ▸ Finset.mem_union_left A hk)
    have htZ : dot (b k) z ≠ 0 := (mem_activeVectorLabels _ _ _).mp (hz.symm ▸ Finset.mem_union_left B hk)
    have ht0 : t ≠ 0 := hkt ▸ div_ne_zero htY htZ
    have hS : S = D \ J := two_group_input_support_at_ratio b E E A B (fun _ h => h) hEA hAB y z hy hz t ht0
    have hJE : J ⊆ E := Finset.filter_subset _ _
    have hJpos : 0 < J.card := Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hkt⟩⟩
    have hiS : i ∈ S := by
      rw [hS]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hi),fun h => hiE (hJE h)⟩
    have hjS : j ∈ S := by
      rw [hS]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hj,fun h => hjE (hJE h)⟩
    have hv : v ≠ 0 := fun he => (mem_activeVectorLabels _ _ _).mp hiS (by simp [he,dot])
    have hvW : v ∈ W := W.sub_mem hyW (W.smul_mem t hzW)
    obtain ⟨hMin,hEightUp,hNineUp⟩ := hAct v hvW hv
    change 8 ≤ S.card at hMin
    change S.card = 8 → finrank F (labelSpan (F := F) c S) ≤ 6 at hEightUp
    change S.card = 9 → finrank F (labelSpan (F := F) a S) + finrank F (labelSpan (F := F) c S) ≤ 13 at hNineUp
    have hSCard : S.card = 10-J.card := by rw [hS,Finset.card_sdiff_of_subset (hJE.trans hED),hD]
    have hJup : J.card ≤ 2 := by omega
    change J.card ≤ 2 ∧ finrank F (labelSpan (F := F) c (D \ J)) ≤ 6
    refine ⟨hJup,?_⟩
    rw [← hS]
    by_cases h₂ : J.card = 2
    · exact hEightUp (by omega)
    have hJ1 : J.card = 1 := by omega
    let T := E \ J
    have hTc : T.card = 5 := by
      change (E \ J).card = 5
      rw [Finset.card_sdiff_of_subset hJE,hE,hJ1]
    have hTi : i ∉ T := fun h => hiE (Finset.mem_sdiff.mp h).1
    have hTj : j ∉ T := fun h => hjE (Finset.mem_sdiff.mp h).1
    have hSub : T ∪ {i,j} ⊆ S := by
      apply Finset.union_subset
      · intro i hi
        obtain ⟨hiE,hiJ⟩ := Finset.mem_sdiff.mp hi
        rw [hS]
        exact Finset.mem_sdiff.mpr ⟨hED hiE,hiJ⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with he | he
        · exact he.symm ▸ hiS
        · exact (Finset.mem_singleton.mp he).symm ▸ hjS
    have hRank := two_separated_labels_raise_rank_by_two a T i j hTi hTj hij p q
      (fun i hi => hEzero i (Finset.mem_sdiff.mp hi).1)
      (hAeval i hi).1 (hAeval i hi).2 (hBeval j hj).1 (hBeval j hj).2
    rw [hFive T hTc] at hRank
    have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) a hSub)
    have hUp := hNineUp (by omega)
    omega
  exact two_label_fibers_of_rank_six_erasures c D E root hED hD hE hLow hRest hEight
    (fun t ht => (hAtRoot t ht).1) (fun t ht => (hAtRoot t ht).2)

theorem two_group_double_roots_no_essential_opposite_label
    (b c : Fin 18 → Vec 8 F) (W : Submodule F (Vec 8 F))
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hA : A.card = 2) (hB : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (v w : Vec 8 F) (hv : v ∈ W) (hw : w ∈ W)
    (hvS : activeVectorLabels b v = E ∪ A) (hwS : activeVectorLabels b w = E ∪ B) [DecidableEq F]
    (hRoot : ∀ t ∈ E.image (fun i => dot (b i) v / dot (b i) w),
      (E.filter (fun i => dot (b i) v / dot (b i) w = t)).card = 2)
    (hSlice : ∀ x ∈ W, x ≠ 0 → (activeVectorLabels b x).card = 8 →
      finrank F (labelSpan (F := F) c (activeVectorLabels b x)) = 6)
    (hFive : ∀ S : Finset (Fin 18), S.card = 5 → 5 ≤ finrank F (labelSpan (F := F) c S)) :
    let D := (E ∪ A) ∪ B
    finrank F (labelSpan (F := F) c D) = 7 →
    ∀ i ∈ D, finrank F (labelSpan (F := F) c (D.erase i)) = 7 := by
  classical
  dsimp only
  intro hRank
  let D := (E ∪ A) ∪ B
  have hD : D.card = 10 := by
    change ((E ∪ A) ∪ B).card = 10
    have hDis : Disjoint (E ∪ A) B := hEB.sup_left hAB
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hEA,hE,hA,hB]
  have hAD : A ⊆ D := fun i hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have hBD : B ⊆ D := fun i hi => Finset.mem_union_right _ hi
  have hED : E ⊆ D := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hAcut : D \ A = E ∪ B := by
    ext i
    change i ∈ ((E ∪ A) ∪ B) \ A ↔ i ∈ E ∪ B
    by_cases hi : i ∈ A
    · have hiE : i ∉ E := fun h => Finset.disjoint_left.mp hEA h hi
      have hiB := Finset.disjoint_left.mp hAB hi
      simp [hi,hiE,hiB]
    · simp [hi]
  have hBcut : D \ B = E ∪ A := by
    ext i
    change i ∈ ((E ∪ A) ∪ B) \ B ↔ i ∈ E ∪ A
    by_cases hi : i ∈ B
    · have hiE : i ∉ E := fun h => Finset.disjoint_left.mp hEB h hi
      have hiA := Finset.disjoint_left.mp hAB.symm hi
      simp [hi,hiE,hiA]
    · simp [hi]
  have hvN : v ≠ 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have hvAct := (mem_activeVectorLabels _ _ _).mp (hvS.symm ▸ Finset.mem_union_left A hi)
    exact fun h => hvAct (by simp [h,dot])
  have hwN : w ≠ 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have hwAct := (mem_activeVectorLabels _ _ _).mp (hwS.symm ▸ Finset.mem_union_left B hi)
    exact fun h => hwAct (by simp [h,dot])
  have hvC := hSlice v hv hvN (by rw [hvS,Finset.card_union_of_disjoint hEA,hE,hA])
  have hwC := hSlice w hw hwN (by rw [hwS,Finset.card_union_of_disjoint hEB,hE,hB])
  rw [hvS,← hBcut] at hvC
  rw [hwS,← hAcut] at hwC
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  let root (i : Fin 18) := dot (b i) v / dot (b i) w
  let t := root i
  let J := E.filter (fun j => root j = t)
  have hJ : J.card = 2 := hRoot t (Finset.mem_image_of_mem root hi)
  have hJE : J ⊆ E := Finset.filter_subset _ _
  have ht : t ≠ 0 := div_ne_zero
    ((mem_activeVectorLabels _ _ _).mp (hvS.symm ▸ Finset.mem_union_left A hi))
    ((mem_activeVectorLabels _ _ _).mp (hwS.symm ▸ Finset.mem_union_left B hi))
  let x := v - t • w
  have hx : x ∈ W := W.sub_mem hv (W.smul_mem t hw)
  have hxS : activeVectorLabels b x = D \ J :=
    two_group_input_support_at_ratio b E E A B (fun _ h => h) hEA hAB v w hvS hwS t ht
  have hx8 : (activeVectorLabels b x).card = 8 := by
    rw [hxS,Finset.card_sdiff_of_subset (hJE.trans hED),hD,hJ]
  have hxN : x ≠ 0 := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (activeVectorLabels b x).card by omega)
    exact fun he => (mem_activeVectorLabels _ _ _).mp hj (by simp [he,dot])
  have hxC := hSlice x hx hxN hx8
  rw [hxS] at hxC
  exact rank_seven_no_essential_labels_from_three_pairs c D A B J hD hAD hBD (hJE.trans hED)
    hAB (hEA.mono_left hJE).symm (hEB.mono_left hJE).symm hA hB hJ hRank hwC hvC hxC (fun S _ => hFive S)

end OctonionRank
