import OctonionRank.LowerBound.FourCircuitCentral
import OctonionRank.LowerBound.ReducibleCircuitRadical

/-! The case of a four-label circuit with a non-singular radical and no central label. Every
label `t` outside the circuit has a root `z` in the null plane `R₀`, and the labels vanishing at
`z` form its group. A singleton group contradicts the thirteen-label obstruction. For two labels
`A, B` of a group, the annihilator of the circuit with `A, B` is a reducible three-space with
radical `z`, and the twelve-label threshold shows that the group has at least five labels. The
two null planes through `z` in these three-spaces force a group of at least five labels to have
a two-dimensional common kernel, so it has at most six labels. Fourteen labels cannot be split
into groups of five or six. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

omit [Field F] in
/-- Membership in the annihilator of the circuit with further labels. -/
theorem four_circuit_mem_labelKernel_union [Field F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S T : Finset (Fin 18)) (v : Vec 8 F)
    (hv : v ∈ labelKernel d.a S) (hT : ∀ i ∈ T, dot (d.a i) v = 0) : v ∈ labelKernel d.a (S ∪ T) :=
  (mem_labelKernel _ _ _).mpr fun i hi => by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp hv i hi
    · exact hT i hi

variable [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
/-- A linear form on a plane has a nonzero root there. -/
theorem four_circuit_root_in_plane (P : Submodule F (Vec 8 F)) (hP : finrank F P = 2)
    (g : Vec 8 F) : ∃ z ∈ P, z ≠ 0 ∧ dot g z = 0 := by
  let f := (dotLinear g).domRestrict P
  have hDim := f.finrank_range_add_finrank_ker
  have hRange := Submodule.finrank_le f.range
  rw [Module.finrank_self] at hRange
  rw [hP] at hDim
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := f.ker)).mp (by omega)
  exact ⟨z.1.1,z.1.2,fun h => hz (Subtype.ext (Subtype.ext h)),z.2⟩

/-- The reducible frame of the annihilator of the circuit with two labels vanishing at a
nonzero null radical vector `z`. -/
theorem four_circuit_group_pair_frame (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (hNoCentral : ∀ i ∉ S, ∃ r ∈ R₀, dot (d.a i) r ≠ 0)
    (z : Vec 8 F) (hzR₀ : z ∈ R₀) (hz : z ≠ 0)
    (A B : Fin 18) (hA : A ∉ S) (hB : B ∉ S) (hAB : A ≠ B)
    (hAz : dot (d.a A) z = 0) (hBz : dot (d.a B) z = 0) :
    ∃ p q : Vec 8 F, p ∈ labelKernel d.a (S ∪ {A,B}) ∧ q ∈ labelKernel d.a (S ∪ {A,B}) ∧
      zornNorm p = 0 ∧ zornNorm q = 0 ∧ zornPolar p q = 1 ∧
      zornPolar p z = 0 ∧ zornPolar q z = 0 ∧
      (∀ g : Vec 8 F, dot g p = 0 → dot g q = 0 → dot g z = 0 →
        ∀ v ∈ labelKernel d.a (S ∪ {A,B}), dot g v = 0) ∧
      (∀ i ∉ S ∪ {A,B}, dot (d.a i) z = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0) := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hDis : Disjoint S {A,B} := by
    rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hA,hB⟩
  have hDim := four_circuit_extended_annihilator_finrank h12 d S {A,B} hS hRank hDis
    (by rw [Finset.card_pair hAB]; omega)
  rw [Finset.card_pair hAB] at hDim
  set V := labelKernel d.a (S ∪ {A,B}) with hVdef
  have hVW : V ≤ labelKernel d.a S := four_circuit_labelKernel_union_le d S {A,B}
  have hzR := hR₀R hzR₀
  have hzV : z ∈ V := four_circuit_mem_labelKernel_union d S {A,B} z (hRW hzR) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hAz
    · rw [Finset.mem_singleton.mp hi]
      exact hBz)
  have hzN : zornNorm z = 0 := ((hR₀mem z).mp hzR₀).2
  -- the radical meets `V` in the line of `z`
  have hInf : finrank F ↥(V ⊓ fourCircuitRadical d S) ≤ 1 := by
    by_contra! hc
    have hSI := Submodule.finrank_sup_add_finrank_inf_eq V (fourCircuitRadical d S)
    have hPZ := four_circuit_polar_zero_of_sup_le hOrth hR hVW (by omega)
    obtain ⟨-,hTS,-,-⟩ := four_circuit_pair_kernel_singular h12 d S {A,B} hS hRank hDis
      (Finset.card_pair hAB) hPZ
    have hLe : V ⊓ fourCircuitRadical d S ≤ R₀ := fun r hr =>
      (hR₀mem r).mpr ⟨hr.2,hTS r hr.1⟩
    have hEq : V ⊓ fourCircuitRadical d S = R₀ :=
      Submodule.eq_of_le_of_finrank_le hLe (by omega)
    obtain ⟨r,hr,hrA⟩ := hNoCentral A hA
    rw [← hEq] at hr
    exact hrA ((mem_labelKernel _ _ _).mp hr.1 A (by simp))
  have hSup : 5 ≤ finrank F ↥(V ⊔ fourCircuitRadical d S) := by
    have hSI := Submodule.finrank_sup_add_finrank_inf_eq V (fourCircuitRadical d S)
    omega
  obtain ⟨p,hp,q,hq,hp0,hq0,hpq⟩ := four_circuit_exists_null_pair_of_sup hOrth hRW hVW hSup
  have hpz : zornPolar p z = 0 := by rw [zornPolar_symm]; exact hOrth z hzR p (hVW hp)
  have hqz : zornPolar q z = 0 := by rw [zornPolar_symm]; exact hOrth z hzR q (hVW hq)
  have hSpanLe : Submodule.span F {z} ≤ fourCircuitRadical d S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzR)
  refine ⟨p,q,hp,hq,hp0,hq0,hpq,hpz,hqz,?_,?_⟩
  · intro g hgp hgq hgz
    exact four_circuit_functional_vanishes_of_pair hOrth hSpanLe (hVW hp) (hVW hq) hpq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzV)) hp hq
      (by rw [finrank_span_singleton hz]; omega) g
      (fun r hr => by
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hr
        change dotLinear g (c • z) = 0
        rw [map_smul]
        change c * dot g z = 0
        rw [hgz,mul_zero]) hgp hgq
  · intro i hi hiz
    have hE : (S ∪ {A,B}).card = 6 := by rw [Finset.card_union_of_disjoint hDis,hS,Finset.card_pair hAB]
    exact zorn_reducible_radical_exception_is_pure d p q z hp0 hq0 hpq hpz hqz hzN hz (S ∪ {A,B}) hE
      (fun j hj => ⟨(mem_labelKernel _ _ _).mp hp j hj,(mem_labelKernel _ _ _).mp hq j hj,
        (mem_labelKernel _ _ _).mp hzV j hj⟩) i hi hiz

/-- A group with at least two labels leaves at most nine labels active at its root. -/
theorem four_circuit_group_active_le_nine (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (hNoCentral : ∀ i ∉ S, ∃ r ∈ R₀, dot (d.a i) r ≠ 0)
    (z : Vec 8 F) (hzR₀ : z ∈ R₀) (hz : z ≠ 0)
    (A B : Fin 18) (hA : A ∉ S) (hB : B ∉ S) (hAB : A ≠ B)
    (hAz : dot (d.a A) z = 0) (hBz : dot (d.a B) z = 0) :
    (activeLabels d z).card ≤ 9 := by
  classical
  obtain ⟨p,q,hp,hq,hp0,hq0,hpq,hpz,hqz,hSpan,hPure⟩ := four_circuit_group_pair_frame h12 d S hS
    hRank R₀ hR₀R hR₀ hR₀mem hNoCentral z hzR₀ hz A B hA hB hAB hAz hBz
  have hDis : Disjoint S {A,B} := by
    rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hA,hB⟩
  have hSupp := four_circuit_extended_annihilator_support h12 d S {A,B} hS hRank hDis (Or.inr
    (Finset.card_pair hAB))
  have hzV : z ∈ labelKernel d.a (S ∪ {A,B}) :=
    four_circuit_mem_labelKernel_union d S {A,B} z
      ((four_circuit_radical_facts d S hS hRank).2.1 (hR₀R hzR₀)) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hAz
        · rw [Finset.mem_singleton.mp hi]
          exact hBz)
  have hCard : (Finset.univ \ (S ∪ {A,B})).card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,Finset.card_pair hAB]
  have hMemL (i : Fin 18) : i ∈ Finset.univ \ (S ∪ {A,B}) ↔ i ∉ S ∪ {A,B} := by simp
  refine four_circuit_twelve_label_reducible_threshold d _ hCard p q z hz hp0 hq0
    ((hR₀mem z).mp hzR₀).2 hpq hpz hqz ?_ ?_ ?_
  · intro i hi
    rw [hMemL,not_not] at hi
    exact ⟨(mem_labelKernel _ _ _).mp hp i hi,(mem_labelKernel _ _ _).mp hq i hi,
      (mem_labelKernel _ _ _).mp hzV i hi⟩
  · intro i hi
    by_contra! hc
    rw [← hSupp] at hi
    obtain ⟨v,hv,hn⟩ := (mem_subspaceSupport _ _ _).mp hi
    exact hn (hSpan (d.a i) hc.1 hc.2.1 hc.2.2 v hv)
  · intro i hi hiz
    exact hPure i ((hMemL i).mp hi) hiz

/-- Two-triple lemma: a label vanishing on the annihilators of the circuit with `X,Y,Z` and with
`X,Y,Z'`, where these four labels have a one-dimensional common annihilator, vanishes on the
annihilator of the circuit with `X,Y`. This contradicts the independence of three labels. -/
theorem four_circuit_two_triples_impossible (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (X Y Z Z' E : Fin 18) (hX : X ∉ S) (hY : Y ∉ S) (hZ : Z ∉ S) (hZ' : Z' ∉ S) (hE : E ∉ S)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXZ' : X ≠ Z') (hYZ : Y ≠ Z) (hYZ' : Y ≠ Z') (hEX : E ≠ X)
    (hEY : E ≠ Y)
    (hK4 : finrank F (labelKernel d.a (S ∪ {X,Y,Z,Z'})) ≤ 1)
    (hE₁ : ∀ v ∈ labelKernel d.a (S ∪ {X,Y,Z}), dot (d.a E) v = 0)
    (hE₂ : ∀ v ∈ labelKernel d.a (S ∪ {X,Y,Z'}), dot (d.a E) v = 0) : False := by
  classical
  have hDim (T : Finset (Fin 18)) (hT : ∀ i ∈ T, i ∉ S) (hc : T.card ≤ 3) :
      finrank F (labelKernel d.a (S ∪ T)) + T.card = 5 :=
    four_circuit_extended_annihilator_finrank h12 d S T hS hRank
      (Finset.disjoint_right.mpr fun i hi => hT i hi) hc
  have hMem (T : Finset (Fin 18)) {i : Fin 18} (hi : i ∈ T) : i ∈ S ∪ T := Finset.mem_union_right _ hi
  have h2 := hDim {X,Y} (by simp [hX,hY]) (by rw [Finset.card_pair hXY]; omega)
  have h3 := hDim {X,Y,Z} (by simp [hX,hY,hZ]) (by
    rw [Finset.card_insert_of_notMem (by simp [hXY,hXZ]),Finset.card_pair hYZ])
  have h3' := hDim {X,Y,Z'} (by simp [hX,hY,hZ']) (by
    rw [Finset.card_insert_of_notMem (by simp [hXY,hXZ']),Finset.card_pair hYZ'])
  have h3E := hDim {X,Y,E} (by simp [hX,hY,hE]) (by
    rw [Finset.card_insert_of_notMem (by simp [hXY,hEX.symm]),Finset.card_pair hEY.symm])
  rw [Finset.card_pair hXY] at h2
  rw [Finset.card_insert_of_notMem (by simp [hXY,hXZ]),Finset.card_pair hYZ] at h3
  rw [Finset.card_insert_of_notMem (by simp [hXY,hXZ']),Finset.card_pair hYZ'] at h3'
  rw [Finset.card_insert_of_notMem (by simp [hXY,hEX.symm]),Finset.card_pair hEY.symm] at h3E
  set K₂ := labelKernel d.a (S ∪ {X,Y})
  set K₃ := labelKernel d.a (S ∪ {X,Y,Z})
  set K₃' := labelKernel d.a (S ∪ {X,Y,Z'})
  have hInf : K₃ ⊓ K₃' ≤ labelKernel d.a (S ∪ {X,Y,Z,Z'}) := by
    rintro v ⟨hv,hv'⟩
    refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi | rfl | rfl | rfl | rfl
    · exact (mem_labelKernel _ _ _).mp hv i (Finset.mem_union_left _ hi)
    · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
    · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
    · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
    · exact (mem_labelKernel _ _ _).mp hv' _ (by simp)
  have hLe₃ : K₃ ≤ K₂ := four_circuit_labelKernel_antitone d
    (Finset.union_subset_union_right (by intro i; simp; tauto))
  have hLe₃' : K₃' ≤ K₂ := four_circuit_labelKernel_antitone d
    (Finset.union_subset_union_right (by intro i; simp; tauto))
  have hSI := Submodule.finrank_sup_add_finrank_inf_eq K₃ K₃'
  have hInfDim := Submodule.finrank_mono hInf
  have hSupEq : K₃ ⊔ K₃' = K₂ := Submodule.eq_of_le_of_finrank_le (sup_le hLe₃ hLe₃') (by omega)
  have hEK₂ : K₂ ≤ labelKernel d.a (S ∪ {X,Y,E}) := by
    intro v hv
    have hvE : dot (d.a E) v = 0 := by
      rw [← hSupEq] at hv
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
      change dotLinear (d.a E) (a + b) = 0
      rw [map_add]
      change dot (d.a E) a + dot (d.a E) b = 0
      rw [hE₁ a ha,hE₂ b hb,add_zero]
    refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi | rfl | rfl | rfl
    · exact (mem_labelKernel _ _ _).mp hv i (Finset.mem_union_left _ hi)
    · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
    · exact (mem_labelKernel _ _ _).mp hv _ (by simp)
    · exact hvE
  have := Submodule.finrank_mono hEK₂
  omega

end OctonionRank
