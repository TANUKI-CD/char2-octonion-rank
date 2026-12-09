import OctonionRank.LowerBound.SmoothConicFrame
import OctonionRank.LowerBound.SmoothConicSupports
import OctonionRank.LowerBound.SmoothRootIncidence

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

noncomputable def conicZeroLabels
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (p q z : Vec 8 F) (t : Option F) : Finset ↥(Finset.univ \ E) := by
  classical
  exact Finset.univ.filter fun i => dot (d.a i.1) (zornConicParameter p q z t) = 0

omit [CharP F 2] [IsAlgClosed F] in
theorem mem_conicZeroLabels
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (p q z : Vec 8 F) (t : Option F) (i : ↥(Finset.univ \ E)) :
    i ∈ conicZeroLabels d E p q z t ↔ dot (d.a i.1) (zornConicParameter p q z t) = 0 := by
  classical
  simp [conicZeroLabels]

omit [CharP F 2] [IsAlgClosed F] in
theorem conic_active_labels_eq_map
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (p q z : Vec 8 F)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    activeLabels d (zornConicParameter p q z t) =
      (Finset.univ \ conicZeroLabels d E p q z t).map
        (Function.Embedding.subtype (fun i => i ∈ Finset.univ \ E)) := by
  classical
  ext i
  constructor
  · intro hi
    have hin := (mem_activeLabels _ _ _).mp hi
    have hL : i ∈ Finset.univ \ E := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
      rcases hEzero i he with ⟨h1,h2,h3⟩
      apply hin
      cases t with
      | none => exact h1
      | some t =>
        change dotLinear (d.a i) (t ^ 2 • p + q + t • z) = 0
        rw [map_add,map_add,map_smul,map_smul]
        change t ^ 2 • dot (d.a i) p + dot (d.a i) q + t • dot (d.a i) z = 0
        simp [h1,h2,h3]
    refine Finset.mem_map.mpr ⟨⟨i,hL⟩, ?_, rfl⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => hin ((mem_conicZeroLabels d E p q z t _).mp h)⟩
  · intro hi
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    exact (mem_activeLabels _ _ _).mpr
      (fun h => (Finset.mem_sdiff.mp hi').2 ((mem_conicZeroLabels d E p q z t i).mpr h))

omit [CharP F 2] [IsAlgClosed F] in
theorem conic_active_count_eq
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (p q z : Vec 8 F)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    (activeLabels d (zornConicParameter p q z t)).card =
      18 - E.card - (conicZeroLabels d E p q z t).card := by
  classical
  rw [conic_active_labels_eq_map d E p q z hEzero t, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin]

theorem zorn_smooth_conic_root_data_contradiction
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    {V : Type*} [Fintype V] [DecidableEq V] (root : V ↪ Option F)
    (hFiveFirst : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hFiveThird : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (hNoFirst : ∀ a : Vec 8 F, a ≠ 0 → zornNorm a = 0 →
      (activeLabels d a).card ≠ 5 ∧ (activeLabels d a).card ≠ 6 ∧
        (activeLabels d a).card ≠ 7)
    (hNoSecond : ∀ b : Vec 8 F, b ≠ 0 → zornNorm b = 0 →
      (activeVectorLabels d.b b).card ≠ 5 ∧ (activeVectorLabels d.b b).card ≠ 6 ∧
        (activeVectorLabels d.b b).card ≠ 7)
    (hNoThird : ∀ c : Vec 8 F, c ≠ 0 → zornNorm c = 0 →
      (activeVectorLabels d.c c).card ≠ 5 ∧ (activeVectorLabels d.c c).card ≠ 6 ∧
        (activeVectorLabels d.c c).card ≠ 7) :
    let Z (v : V) := conicZeroLabels d E p q z (root v)
    (∀ i : ↥(Finset.univ \ E), (Finset.univ.filter fun v => i ∈ Z v).card = 2) →
    (∀ v, (Z v).card = 2 ∨ (Z v).card = 3 ∨ (Z v).card = 4 ∨ (Z v).card = 8) →
    (∃ v, (Z v).card = 4) →
    (∀ v w, (Z v).card = 2 → (Z w).card = 4 → 1 ≤ (Z v ∩ Z w).card) →
    (∀ v w, (Z v).card = 3 → (Z w).card = 4 → 2 ≤ (Z v ∩ Z w).card) →
    (∀ v w, v ≠ w → (Z v).card = 4 → (Z w).card = 4 →
      (Z v ∩ Z w).card = 0 ∨ (Z v ∩ Z w).card = 3) →
    False := by
  classical
  dsimp only
  intro hRoots hDegrees hQuartic hTwo hThree hQQ
  let Z (v : V) := conicZeroLabels d E p q z (root v)
  let L := Finset.univ \ E
  let j : L ↪ Fin 18 := ⟨Subtype.val, Subtype.val_injective⟩
  let a (v : V) := zornConicParameter p q z (root v)
  have hL : L.card = 12 := by
    change (Finset.univ \ E).card = 12
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin, hE]
  have hJL : Finset.univ.map j = L := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
      exact k.2
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  have hA (v : V) : activeLabels d (a v) = (Finset.univ \ Z v).map j :=
    conic_active_labels_eq_map d E p q z hEzero (root v)
  have hACard (v : V) : (activeLabels d (a v)).card = 12 - (Z v).card := by
    rw [hA, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_coe, hL]
  obtain ⟨hParam,hPair⟩ := zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz
  have hShort (v w : V) (hne : v ≠ w) (hV : (Z v).card = 8) (hW : (Z w).card = 8) :
      Disjoint (Finset.univ \ Z v) (Finset.univ \ Z w) := by
    have hV4 : (activeLabels d (a v)).card = 4 := by rw [hACard, hV]
    have hW4 : (activeLabels d (a w)).card = 4 := by rw [hACard, hW]
    have hN := hPair (root v) (root w) (fun he => hne (root.injective he))
    have hDiff (s : F) : a w ≠ s • a v := by
      intro he
      apply hN
      change zornPolar (a v) (a w) = 0
      have hNull := (hParam (root v)).2.1
      rw [he, zornPolar_smul_right, zornPolar_self, hNull, mul_zero, mul_zero]
    have he := zorn_short_pair_disjoint d (hParam (root v)).1 hDiff hV4 hW4
    rw [hA, hA] at he
    exact Finset.disjoint_left.mpr fun i hi hj =>
      Finset.disjoint_left.mp he (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
        (Finset.mem_map.mpr ⟨i,hj,rfl⟩)
  have hLabels : Fintype.card L = 12 := by rw [Fintype.card_coe,hL]
  obtain ⟨v,w,t,hvw,hV,hW,hT,hCommon,hCActive⟩ :=
    smooth_root_incidence_short_and_quartic Z hLabels hRoots hDegrees hQuartic
      hTwo hThree hQQ hShort
  let p' := a v
  let q₀ := a w
  let x := a t
  let s := (zornPolar p' q₀)⁻¹
  let q' := s • q₀
  have hs : s ≠ 0 := inv_ne_zero (hPair (root v) (root w) (fun he => hvw (root.injective he)))
  have hPairNorm : zornPolar p' q' = 1 := by
    change zornPolar p' (s • q₀) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ (hPair (root v) (root w) (fun he => hvw (root.injective he)))
  have hqn : zornNorm q' = 0 := by
    change zornNorm (s • q₀) = 0
    rw [zornNorm_smul, (hParam (root w)).2.1, mul_zero]
  have hq'z : zornPolar q' z = 0 := by
    change zornPolar (s • q₀) z = 0
    rw [zornPolar_smul_left, (hParam (root w)).2.2, mul_zero]
  have hqS : activeLabels d q' = activeLabels d (a w) := activeLabels_scale_nonzero d s hs q₀
  let C := (Z v ∩ Z w).map j
  have hPart : Finset.univ \ E = activeLabels d p' ∪ activeLabels d q' ∪ C := by
    have he : (Finset.univ \ Z v) ∪ (Finset.univ \ Z w) ∪ (Z v ∩ Z w) = Finset.univ := by
      ext i
      by_cases hv : i ∈ Z v <;> by_cases hw : i ∈ Z w <;> simp [hv,hw]
    change L = activeLabels d (a v) ∪ activeLabels d q' ∪ C
    rw [hqS, hA, hA, show C = (Z v ∩ Z w).map j from rfl, ← Finset.map_union,
      ← Finset.map_union, he, hJL]
  have hxL : activeLabels d x ⊆ L := by
    change activeLabels d (a t) ⊆ L
    rw [hA]
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact k.2
  have hEx : Disjoint E (activeLabels d x) := Finset.disjoint_left.mpr fun i hi hx' =>
    (Finset.mem_sdiff.mp (hxL hx')).2 hi
  have hCx : C ⊆ activeLabels d x := by
    change C ⊆ activeLabels d (a t)
    rw [hA]
    exact Finset.map_subset_map.mpr hCActive
  have hZ : activeLabels d z ⊆ activeLabels d p' ∪ activeLabels d q' ∪ C := by
    rw [← hPart]
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (mem_activeLabels _ _ _).mp hi (hEzero i h).2.2⟩
  exact zorn_smooth_six_support_contradiction d p' q' z x (hParam (root v)).2.1 hqn hPairNorm
    (hParam (root v)).2.2 hq'z hz (hParam (root t)).1 (hParam (root t)).2.1
    (by change (activeLabels d (a v)).card = 4; rw [hACard,hV])
    (by rw [hqS,hACard,hW])
    (by change (activeLabels d (a t)).card = 8; rw [hACard,hT])
    E C hE hPart hEx hCx hZ hFiveFirst hFiveThird hNoFirst hNoSecond hNoThird

end OctonionRank
