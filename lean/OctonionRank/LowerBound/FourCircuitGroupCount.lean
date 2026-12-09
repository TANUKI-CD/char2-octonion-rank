import OctonionRank.LowerBound.FourCircuitGroups

/-! Incidence of a group of labels with a common root `z` in the null plane, and the final
count excluding a four-label circuit with non-singular radical and no central label. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- Secant lemma. For two labels `X, Y` of a group with root `z`, the other labels of the group
vanish on one of the two null planes through `z` in the annihilator of the circuit with `X, Y`.
If `Z, Z'` are two further labels with `X, Y, Z, Z'` independent modulo the circuit, a fifth label
`E` of the group vanishes on the annihilator of the circuit with `X, Y, Z` or with `X, Y, Z'`. -/
theorem four_circuit_group_secant (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (hNoCentral : ∀ i ∉ S, ∃ r ∈ R₀, dot (d.a i) r ≠ 0)
    (z : Vec 8 F) (hzR₀ : z ∈ R₀) (hz : z ≠ 0)
    (X Y Z Z' E : Fin 18) (hX : X ∉ S) (hY : Y ∉ S) (hZ : Z ∉ S) (hZ' : Z' ∉ S) (hE : E ∉ S)
    (hXY : X ≠ Y) (hZX : Z ≠ X) (hZY : Z ≠ Y) (hZ'X : Z' ≠ X) (hZ'Y : Z' ≠ Y)
    (hEX : E ≠ X) (hEY : E ≠ Y)
    (hXz : dot (d.a X) z = 0) (hYz : dot (d.a Y) z = 0) (hZz : dot (d.a Z) z = 0)
    (hZ'z : dot (d.a Z') z = 0) (hEz : dot (d.a E) z = 0)
    (hK4 : finrank F (labelKernel d.a (S ∪ {X,Y,Z,Z'})) ≤ 1) :
    (∀ v ∈ labelKernel d.a (S ∪ {X,Y,Z}), dot (d.a E) v = 0) ∨
      (∀ v ∈ labelKernel d.a (S ∪ {X,Y,Z'}), dot (d.a E) v = 0) := by
  classical
  obtain ⟨p,q,hp,hq,hp0,hq0,hpq,hpz,hqz,-,hPure⟩ := four_circuit_group_pair_frame h12 d S hS hRank
    R₀ hR₀R hR₀ hR₀mem hNoCentral z hzR₀ hz X Y hX hY hXY hXz hYz
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hzW : z ∈ labelKernel d.a S := hRW (hR₀R hzR₀)
  have hzV : z ∈ labelKernel d.a (S ∪ {X,Y}) := four_circuit_mem_labelKernel_union d S {X,Y} z hzW (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hXz
    · rw [Finset.mem_singleton.mp hi]
      exact hYz)
  have hVW := four_circuit_labelKernel_union_le d S {X,Y}
  have hNotSpan (u : Vec 8 F) (hu : u = p ∨ u = q) : u ∉ Submodule.span F {z} := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rcases hu with hu | hu
    · rw [← hu,zornPolar_smul_left,zornPolar_symm,hqz,mul_zero] at hpq
      exact zero_ne_one hpq
    · rw [← hu,zornPolar_smul_right,hpz,mul_zero] at hpq
      exact zero_ne_one hpq
  have hAt (W' : Fin 18) (hW' : W' ∉ S) (hW'X : W' ≠ X) (hW'Y : W' ≠ Y) (hW'z : dot (d.a W') z = 0) :
      dot (d.a W') p = 0 ∨ dot (d.a W') q = 0 :=
    hPure W' (by simp [hW',hW'X,hW'Y]) hW'z
  -- the annihilator of the circuit with `X, Y, W'` is the plane through `z` and `u`
  have hPlane (W' : Fin 18) (hW' : W' ∉ S) (hW'X : W' ≠ X) (hW'Y : W' ≠ Y)
      (hW'z : dot (d.a W') z = 0) (u : Vec 8 F) (hu : u = p ∨ u = q) (hW'u : dot (d.a W') u = 0) :
      labelKernel d.a (S ∪ {X,Y,W'}) = Submodule.span F {z} ⊔ Submodule.span F {u} := by
    have huV : u ∈ labelKernel d.a (S ∪ {X,Y}) := by rcases hu with rfl | rfl <;> assumption
    have hMem (v : Vec 8 F) (hv : v ∈ labelKernel d.a (S ∪ {X,Y})) (hvW : dot (d.a W') v = 0) :
        v ∈ labelKernel d.a (S ∪ {X,Y,W'}) := by
      refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hi | rfl | rfl | rfl
      · exact (mem_labelKernel _ _ _).mp hv i (Finset.mem_union_left _ hi)
      · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
      · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
      · exact hvW
    have hLe : Submodule.span F {z} ⊔ Submodule.span F {u} ≤ labelKernel d.a (S ∪ {X,Y,W'}) :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hMem z hzV hW'z)))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hMem u huV hW'u)))
    have hDis : Disjoint S {X,Y,W'} := by
      simp only [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
      exact ⟨hX,hY,hW'⟩
    have hDim := four_circuit_extended_annihilator_finrank h12 d S {X,Y,W'} hS hRank hDis (by
      rw [Finset.card_insert_of_notMem (by simp [hXY,hW'X.symm]),Finset.card_pair hW'Y.symm])
    rw [Finset.card_insert_of_notMem (by simp [hXY,hW'X.symm]),Finset.card_pair hW'Y.symm] at hDim
    refine (Submodule.eq_of_le_of_finrank_le hLe ?_).symm
    rw [Submodule.finrank_sup_span_singleton (hNotSpan u hu),finrank_span_singleton hz]
    omega
  have hVan (W' : Fin 18) (hW' : W' ∉ S) (hW'X : W' ≠ X) (hW'Y : W' ≠ Y)
      (hW'z : dot (d.a W') z = 0) (u : Vec 8 F) (hu : u = p ∨ u = q) (hW'u : dot (d.a W') u = 0)
      (g : Vec 8 F) (hgz : dot g z = 0) (hgu : dot g u = 0) :
      ∀ v ∈ labelKernel d.a (S ∪ {X,Y,W'}), dot g v = 0 := by
    intro v hv
    rw [hPlane W' hW' hW'X hW'Y hW'z u hu hW'u] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨c',rfl⟩ := Submodule.mem_span_singleton.mp hb
    change dotLinear g (c • z + c' • u) = 0
    rw [map_add,map_smul,map_smul]
    change c * dot g z + c' * dot g u = 0
    rw [hgz,hgu,mul_zero,mul_zero,add_zero]
  -- `Z` and `Z'` cannot vanish at the same member of the frame
  have hConflict (u : Vec 8 F) (hu : u = p ∨ u = q) (hZu : dot (d.a Z) u = 0)
      (hZ'u : dot (d.a Z') u = 0) : False := by
    have hLe : labelKernel d.a (S ∪ {X,Y,Z}) ≤ labelKernel d.a (S ∪ {X,Y,Z,Z'}) := by
      intro v hv
      have hvZ' := hVan Z hZ hZX hZY hZz u hu hZu (d.a Z') hZ'z hZ'u v hv
      refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hi | rfl | rfl | rfl | rfl
      · exact (mem_labelKernel _ _ _).mp hv i (Finset.mem_union_left _ hi)
      · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
      · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
      · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
      · exact hvZ'
    have h := Submodule.finrank_mono hLe
    rw [hPlane Z hZ hZX hZY hZz u hu hZu,Submodule.finrank_sup_span_singleton (hNotSpan u hu),
      finrank_span_singleton hz] at h
    omega
  have hp' : p = p ∨ p = q := Or.inl rfl
  have hq' : q = p ∨ q = q := Or.inr rfl
  rcases hAt Z hZ hZX hZY hZz with hZp | hZq
  · rcases hAt Z' hZ' hZ'X hZ'Y hZ'z with hZ'p | hZ'q
    · exact (hConflict p hp' hZp hZ'p).elim
    · rcases hAt E hE hEX hEY hEz with hEp | hEq
      · exact Or.inl (hVan Z hZ hZX hZY hZz p hp' hZp (d.a E) hEz hEp)
      · exact Or.inr (hVan Z' hZ' hZ'X hZ'Y hZ'z q hq' hZ'q (d.a E) hEz hEq)
  · rcases hAt Z' hZ' hZ'X hZ'Y hZ'z with hZ'p | hZ'q
    · rcases hAt E hE hEX hEY hEz with hEp | hEq
      · exact Or.inr (hVan Z' hZ' hZ'X hZ'Y hZ'z p hp' hZ'p (d.a E) hEz hEp)
      · exact Or.inl (hVan Z hZ hZX hZY hZz q hq' hZq (d.a E) hEz hEq)
    · exact (hConflict q hq' hZq hZ'q).elim

open Classical in
/-- A group of at least five labels with a common root has a two-dimensional common annihilator
modulo the circuit, so it has at most six labels. -/
theorem four_circuit_group_card_le_six (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (hNoCentral : ∀ i ∉ S, ∃ r ∈ R₀, dot (d.a i) r ≠ 0)
    (z : Vec 8 F) (hzR₀ : z ∈ R₀) (hz : z ≠ 0)
    (hG5 : 5 ≤ ((Finset.univ \ S).filter fun i => dot (d.a i) z = 0).card) :
    ((Finset.univ \ S).filter fun i => dot (d.a i) z = 0).card ≤ 6 := by
  classical
  set G := (Finset.univ \ S).filter fun i => dot (d.a i) z = 0 with hGdef
  have hG (i : Fin 18) : i ∈ G ↔ i ∉ S ∧ dot (d.a i) z = 0 := by simp [G]
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hSub (T T' : Finset (Fin 18)) (h : T ⊆ T') : labelKernel d.a (S ∪ T') ≤ labelKernel d.a (S ∪ T) :=
    four_circuit_labelKernel_antitone d (Finset.union_subset_union_right h)
  obtain ⟨T,hTG,hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ G.card by omega)
  obtain ⟨A,B,C,hAB,hAC,hBC,rfl⟩ := Finset.card_eq_three.mp hT3
  have hAG := hTG (by simp : A ∈ ({A,B,C} : Finset (Fin 18)))
  have hBG := hTG (by simp : B ∈ ({A,B,C} : Finset (Fin 18)))
  have hCG := hTG (by simp : C ∈ ({A,B,C} : Finset (Fin 18)))
  obtain ⟨hA,hAz⟩ := (hG A).mp hAG
  obtain ⟨hB,hBz⟩ := (hG B).mp hBG
  obtain ⟨hC,hCz⟩ := (hG C).mp hCG
  have hDis3 : Disjoint S {A,B,C} := by
    simp only [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hA,hB,hC⟩
  have hK3 := four_circuit_extended_annihilator_finrank h12 d S {A,B,C} hS hRank hDis3 (by
    rw [hT3])
  rw [hT3] at hK3
  by_cases hAll : ∀ D ∈ G, ∀ v ∈ labelKernel d.a (S ∪ {A,B,C}), dot (d.a D) v = 0
  · have hLe : labelKernel d.a (S ∪ {A,B,C}) ≤ labelKernel d.a (S ∪ G) := fun v hv =>
      four_circuit_mem_labelKernel_union d S G v (four_circuit_labelKernel_union_le d S _ hv)
        (fun D hD => hAll D hD v hv)
    have hDim := Submodule.finrank_mono hLe
    have h8 := zorn_two_subspace_support_lower d (labelKernel d.a (S ∪ G)) (by omega)
    have hSupp := Finset.card_le_card (four_circuit_labelKernel_support_subset d (S ∪ G))
    have hDisG : Disjoint S G := Finset.disjoint_right.mpr fun i hi => ((hG i).mp hi).1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDisG,hS] at hSupp
    omega
  · push Not at hAll
    obtain ⟨D,hDG,v,hv,hvD⟩ := hAll
    obtain ⟨hD,hDz⟩ := (hG D).mp hDG
    have hDA : D ≠ A := fun h => hvD (h ▸ (mem_labelKernel _ _ _).mp hv A (by simp))
    have hDB : D ≠ B := fun h => hvD (h ▸ (mem_labelKernel _ _ _).mp hv B (by simp))
    have hDC : D ≠ C := fun h => hvD (h ▸ (mem_labelKernel _ _ _).mp hv C (by simp))
    have hK4 : finrank F (labelKernel d.a (S ∪ {A,B,C,D})) ≤ 1 := by
      have hLt : labelKernel d.a (S ∪ {A,B,C,D}) < labelKernel d.a (S ∪ {A,B,C}) := by
        refine lt_of_le_of_ne (hSub _ _ (by simp [Finset.insert_subset_iff])) fun he => hvD ?_
        rw [← he] at hv
        exact (mem_labelKernel _ _ _).mp hv D (by simp)
      have := Submodule.finrank_lt_finrank_of_lt hLt
      omega
    obtain ⟨E,hEG,hE4⟩ : ∃ E ∈ G, E ∉ ({A,B,C,D} : Finset (Fin 18)) := by
      by_contra! hc
      have := Finset.card_le_card (show G ⊆ {A,B,C,D} from hc)
      have h4 := Finset.card_le_four (a := A) (b := B) (c := C) (d := D)
      omega
    obtain ⟨hE,hEz⟩ := (hG E).mp hEG
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hE4
    obtain ⟨hEA,hEB,hEC,hED⟩ := hE4
    have hK4' (X Y Z Z' : Fin 18) (h : ({A,B,C,D} : Finset (Fin 18)) ⊆ {X,Y,Z,Z'}) :
        finrank F (labelKernel d.a (S ∪ {X,Y,Z,Z'})) ≤ 1 :=
      (Submodule.finrank_mono (hSub _ _ h)).trans hK4
    have hEq (T T' : Finset (Fin 18)) (h : T ⊆ T') (hT : ∀ v ∈ labelKernel d.a (S ∪ T), dot (d.a E) v = 0) :
        ∀ v ∈ labelKernel d.a (S ∪ T'), dot (d.a E) v = 0 := fun v hv => hT v (hSub _ _ h hv)
    have hSec₁ := four_circuit_group_secant h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem hNoCentral z hzR₀ hz
      A B C D E hA hB hC hD hE hAB hAC.symm hBC.symm hDA hDB hEA hEB hAz hBz hCz hDz hEz hK4
    have hSec₂ := four_circuit_group_secant h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem hNoCentral z hzR₀ hz
      C D A B E hC hD hA hB hE hDC.symm hAC hDA.symm hBC hDB.symm hEC hED hCz hDz hAz hBz hEz
      (hK4' C D A B (by simp [Finset.insert_subset_iff]))
    exfalso
    rcases hSec₁ with h₁ | h₁ <;> rcases hSec₂ with h₂ | h₂
    · -- `ABC` and `CDA`: common pair `A, C`
      exact four_circuit_two_triples_impossible h12 d S hS hRank A C B D E hA hC hB hD hE hAC
        hAB hDA.symm hBC.symm hDC.symm hEA hEC (hK4' A C B D (by simp [Finset.insert_subset_iff]))
        (hEq _ _ (by simp [Finset.insert_subset_iff]) h₁) (hEq _ _ (by simp [Finset.insert_subset_iff]) h₂)
    · -- `ABC` and `CDB`: common pair `B, C`
      exact four_circuit_two_triples_impossible h12 d S hS hRank B C A D E hB hC hA hD hE hBC
        hAB.symm hDB.symm hAC.symm hDC.symm hEB hEC (hK4' B C A D (by simp [Finset.insert_subset_iff]))
        (hEq _ _ (by simp [Finset.insert_subset_iff]) h₁) (hEq _ _ (by simp [Finset.insert_subset_iff]) h₂)
    · -- `ABD` and `CDA`: common pair `A, D`
      exact four_circuit_two_triples_impossible h12 d S hS hRank A D B C E hA hD hB hC hE hDA.symm
        hAB hAC hDB hDC hEA hED (hK4' A D B C (by simp [Finset.insert_subset_iff]))
        (hEq _ _ (by simp [Finset.insert_subset_iff]) h₁) (hEq _ _ (by simp [Finset.insert_subset_iff]) h₂)
    · -- `ABD` and `CDB`: common pair `B, D`
      exact four_circuit_two_triples_impossible h12 d S hS hRank B D A C E hB hD hA hC hE hDB.symm
        hAB.symm hBC hDA hDC hEB hED (hK4' B D A C (by simp [Finset.insert_subset_iff]))
        (hEq _ _ (by simp [Finset.insert_subset_iff]) h₁) (hEq _ _ (by simp [Finset.insert_subset_iff]) h₂)

open Classical in
/-- A four-label circuit with non-singular radical cannot be without central labels. -/
theorem four_circuit_no_central_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (hNoCentral : ∀ i ∉ S, ∃ r ∈ R₀, dot (d.a i) r ≠ 0) : False := by
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  let G (z : Vec 8 F) : Finset (Fin 18) := (Finset.univ \ S).filter fun i => dot (d.a i) z = 0
  have hGmem (z : Vec 8 F) (i : Fin 18) : i ∈ G z ↔ i ∉ S ∧ dot (d.a i) z = 0 := by simp [G]
  have hGsub (z : Vec 8 F) : G z ⊆ Finset.univ \ S := Finset.filter_subset _ _
  have hCompl : (Finset.univ \ S).card = 14 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS]
  have hGroup (t : Fin 18) (ht : t ∉ S) : ∃ z ∈ R₀, z ≠ 0 ∧ dot (d.a t) z = 0 ∧
      5 ≤ (G z).card ∧ (G z).card ≤ 6 := by
    obtain ⟨z,hzR₀,hz,hzt⟩ := four_circuit_root_in_plane R₀ hR₀ (d.a t)
    have hz0 : zornNorm z = 0 := ((hR₀mem z).mp hzR₀).2
    obtain ⟨s,hs,hst,hsz⟩ : ∃ s ∉ S, s ≠ t ∧ dot (d.a s) z = 0 := by
      by_contra! hc
      exact four_circuit_single_kernel_all_active_impossible h13 h12 d S hS hRank t ht z (hR₀R hzR₀)
        hzt hz hz0 hc
    have h9 := four_circuit_group_active_le_nine h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem hNoCentral z
      hzR₀ hz t s ht hs hst.symm hzt hsz
    have hAct : activeLabels d z = (Finset.univ \ S) \ G z :=
      four_circuit_active_labels_eq d (Finset.univ \ S) (G z) z
        (fun i hi => (mem_labelKernel _ _ _).mp (hRW (hR₀R hzR₀)) i (by simpa using hi))
        (fun i hi => by
          rw [hGmem]
          exact ⟨fun h => ⟨(Finset.mem_sdiff.mp hi).2,h⟩,fun h => h.2⟩)
    rw [hAct,Finset.card_sdiff_of_subset (hGsub z),hCompl] at h9
    have h5 : 5 ≤ (G z).card := by
      have := Finset.card_le_card (hGsub z)
      omega
    exact ⟨z,hzR₀,hz,hzt,h5,four_circuit_group_card_le_six h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem
      hNoCentral z hzR₀ hz h5⟩
  have hDisjoint (z₁ z₂ : Vec 8 F) (hz₁ : z₁ ∈ R₀) (hz₂ : z₂ ∈ R₀) (hz₁N : z₁ ≠ 0) (hz₂N : z₂ ≠ 0)
      (t : Fin 18) (htz₂ : dot (d.a t) z₂ = 0) (htz₁ : dot (d.a t) z₁ ≠ 0) :
      Disjoint (G z₁) (G z₂) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨hs,hsz₁⟩ := (hGmem z₁ s).mp hs₁
    obtain ⟨-,hsz₂⟩ := (hGmem z₂ s).mp hs₂
    have hNot : z₂ ∉ Submodule.span F {z₁} := by
      intro h
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
      have hc : c * dot (d.a t) z₁ = 0 := by
        rw [← htz₂]
        change c * dotLinear (d.a t) z₁ = dotLinear (d.a t) (c • z₁)
        rw [map_smul]
        rfl
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hz₂N (by rw [hc,zero_smul])
      · exact htz₁ hc
    have hLe : Submodule.span F {z₁} ⊔ Submodule.span F {z₂} ≤ R₀ :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz₁))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz₂))
    have hEq := Submodule.eq_of_le_of_finrank_le hLe (by
      rw [Submodule.finrank_sup_span_singleton hNot,finrank_span_singleton hz₁N,hR₀])
    obtain ⟨r,hr,hrs⟩ := hNoCentral s hs
    rw [← hEq] at hr
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨c',rfl⟩ := Submodule.mem_span_singleton.mp hb
    apply hrs
    change dotLinear (d.a s) (c • z₁ + c' • z₂) = 0
    rw [map_add,map_smul,map_smul]
    change c * dot (d.a s) z₁ + c' * dot (d.a s) z₂ = 0
    rw [hsz₁,hsz₂,mul_zero,mul_zero,add_zero]
  obtain ⟨t₁,ht₁⟩ : ∃ t, t ∉ S := by
    by_contra! h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin 18)) ⊆ S)
    rw [Finset.card_univ,Fintype.card_fin,hS] at this
    omega
  obtain ⟨z₁,hz₁,hz₁N,ht₁z₁,h₁5,h₁6⟩ := hGroup t₁ ht₁
  obtain ⟨t₂,ht₂⟩ : ((Finset.univ \ S) \ G z₁).Nonempty := by
    rw [← Finset.card_pos,Finset.card_sdiff_of_subset (hGsub z₁),hCompl]
    omega
  obtain ⟨ht₂S,ht₂G⟩ := Finset.mem_sdiff.mp ht₂
  have ht₂S' : t₂ ∉ S := (Finset.mem_sdiff.mp ht₂S).2
  obtain ⟨z₂,hz₂,hz₂N,ht₂z₂,h₂5,h₂6⟩ := hGroup t₂ ht₂S'
  have ht₂z₁ : dot (d.a t₂) z₁ ≠ 0 := fun h => ht₂G ((hGmem z₁ t₂).mpr ⟨ht₂S',h⟩)
  have hD₁₂ := hDisjoint z₁ z₂ hz₁ hz₂ hz₁N hz₂N t₂ ht₂z₂ ht₂z₁
  obtain ⟨t₃,ht₃⟩ : ((Finset.univ \ S) \ (G z₁ ∪ G z₂)).Nonempty := by
    rw [← Finset.card_pos,Finset.card_sdiff_of_subset (Finset.union_subset (hGsub z₁) (hGsub z₂)),
      hCompl,Finset.card_union_of_disjoint hD₁₂]
    omega
  obtain ⟨ht₃S,ht₃G⟩ := Finset.mem_sdiff.mp ht₃
  have ht₃S' : t₃ ∉ S := (Finset.mem_sdiff.mp ht₃S).2
  obtain ⟨z₃,hz₃,hz₃N,ht₃z₃,h₃5,h₃6⟩ := hGroup t₃ ht₃S'
  have ht₃z₁ : dot (d.a t₃) z₁ ≠ 0 := fun h =>
    ht₃G (Finset.mem_union_left _ ((hGmem z₁ t₃).mpr ⟨ht₃S',h⟩))
  have ht₃z₂ : dot (d.a t₃) z₂ ≠ 0 := fun h =>
    ht₃G (Finset.mem_union_right _ ((hGmem z₂ t₃).mpr ⟨ht₃S',h⟩))
  have hD₁₃ := hDisjoint z₁ z₃ hz₁ hz₃ hz₁N hz₃N t₃ ht₃z₃ ht₃z₁
  have hD₂₃ := hDisjoint z₂ z₃ hz₂ hz₃ hz₂N hz₃N t₃ ht₃z₃ ht₃z₂
  have hUnion : G z₁ ∪ G z₂ ∪ G z₃ ⊆ Finset.univ \ S :=
    Finset.union_subset (Finset.union_subset (hGsub z₁) (hGsub z₂)) (hGsub z₃)
  have hCard := Finset.card_le_card hUnion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD₁₃,hD₂₃⟩),
    Finset.card_union_of_disjoint hD₁₂,hCompl] at hCard
  omega

end OctonionRank
