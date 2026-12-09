import OctonionRank.LowerBound.SingularThreeTwelveWideLosses

/-! At most one group of an eleven-label canonical restriction has a second-input Gale loss, and
that loss is one; the same holds on the output side. Two losses would produce an element of the
extra-killing pencil `K` supported on at most two groups, hence on at most six labels, and six
labels force two triple groups, which are excluded by the pencil obstruction. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem stt_exists_independent_pair {ι : Type*} [Fintype ι] (V0 : Submodule F (ι → F))
    (h : 2 ≤ finrank F V0) :
    ∃ v1 ∈ V0, ∃ v2 ∈ V0, ∀ a b : F, a • v1 + b • v2 = 0 → a = 0 ∧ b = 0 := by
  let bs := Module.finBasis F V0
  have hi : LinearIndependent F ![bs ⟨0, by omega⟩, bs ⟨1, by omega⟩] := by
    have := bs.linearIndependent.comp ![⟨0, by omega⟩, ⟨1, by omega⟩] (by
      intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all [Fin.ext_iff])
    convert this using 1
    funext k; fin_cases k <;> rfl
  refine ⟨_, (bs ⟨0, by omega⟩).2, _, (bs ⟨1, by omega⟩).2, fun a b hab => ?_⟩
  apply LinearIndependent.pair_iff.mp hi
  apply Subtype.ext
  simpa using hab

theorem stt_disjoint_support_independent {ι : Type*} {J K : Finset ι} (hJK : Disjoint J K)
    {v1 v2 : ι → F} (hv1 : v1 ∈ labelSupported (F := F) J) (hv2 : v2 ∈ labelSupported (F := F) K)
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) : ∀ a b : F, a • v1 + b • v2 = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  obtain ⟨i, hi⟩ : ∃ i, v1 i ≠ 0 := by
    by_contra hc; push Not at hc; exact h1 (funext hc)
  have hiJ : i ∈ J := by by_contra hn; exact hi (hv1 i hn)
  have hiK : i ∉ K := Finset.disjoint_left.mp hJK hiJ
  have ha : a = 0 := by
    have := congrFun hab i
    simp [hv2 i hiK] at this
    exact this.resolve_right hi
  subst ha
  refine ⟨rfl, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, v2 j ≠ 0 := by
    by_contra hc; push Not at hc; exact h2 (funext hc)
  have := congrFun hab j
  simp at this
  exact this.resolve_right hj

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) [CharP F 2] [IsAlgClosed F]

/-- Three-term combinations of `e₆` and two second inputs. -/
noncomputable def sttTriple (u0 u1 u2 : Vec 8 F) : (Fin 3 → F) →ₗ[F] Vec 8 F :=
  (LinearMap.proj 0 : (Fin 3 → F) →ₗ[F] F).smulRight u0 +
    (LinearMap.proj 1 : (Fin 3 → F) →ₗ[F] F).smulRight u1 +
    (LinearMap.proj 2 : (Fin 3 → F) →ₗ[F] F).smulRight u2

theorem sttTriple_apply (u0 u1 u2 : Vec 8 F) (w : Fin 3 → F) :
    sttTriple u0 u1 u2 w = w 0 • u0 + w 1 • u1 + w 2 • u2 := rfl

theorem stt_dot_triple (a u0 u1 u2 : Vec 8 F) (w : Fin 3 → F) :
    dot a (sttTriple u0 u1 u2 w) = w 0 * dot a u0 + w 1 * dot a u1 + w 2 * dot a u2 := by
  simp only [sttTriple_apply, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem stt_dot_triple_left (a u0 u1 u2 : Vec 8 F) (w : Fin 3 → F) :
    dot (sttTriple u0 u1 u2 w) a = w 0 * dot u0 a + w 1 * dot u1 a + w 2 * dot u2 a := by
  simp only [sttTriple_apply, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Two independent second-input loss vectors on groups give an element of `K` supported on the
two groups. -/
theorem stt_two_lossB_element (h11 : (canonicalLocal d).card = 11)
    {J1 J2 : Finset (canonicalLocal d)} (hJ1 : J1 ∈ formGroups (localForm d))
    (hJ2 : J2 ∈ formGroups (localForm d)) {v1 v2 : canonicalLocal d → F}
    (hv1 : v1 ∈ LinearMap.range (localSecond d) ⊓ labelSupported J1)
    (hv2 : v2 ∈ LinearMap.range (localSecond d) ⊓ labelSupported J2)
    (hind : ∀ a b : F, a • v1 + b • v2 = 0 → a = 0 ∧ b = 0) :
    ∃ y ∈ labelKernel d.b (canonicalExtras d), y ≠ 0 ∧
      activeVectorLabels d.b y ⊆ sttLabels d J1 ∪ sttLabels d J2 := by
  classical
  obtain ⟨⟨y1, rfl⟩, hs1⟩ := hv1
  obtain ⟨⟨y2, rfl⟩, hs2⟩ := hv2
  have hloc (J : Finset (canonicalLocal d)) (y : Vec 8 F) (hs : localSecond d y ∈ labelSupported J) :
      ∀ i ∈ canonicalLocal d, i ∉ sttLabels d J → dot (d.b i) y = 0 := by
    intro i hi hn
    have := hs ⟨i, hi⟩ (fun hm => hn ((mem_sttLabels d J i).mpr ⟨hi, hm⟩))
    rwa [localSecond_apply] at this
  obtain ⟨ℓ1, hℓ1, hp1⟩ := group_proportional d hJ1
  obtain ⟨ℓ2, hℓ2, hp2⟩ := group_proportional d hJ2
  have hy1 := stt_group_input_scalarBlock d _ ℓ1 hℓ1 hp1 y1 (hloc J1 y1 hs1)
  have hy2 := stt_group_input_scalarBlock d _ ℓ2 hℓ2 hp2 y2 (hloc J2 y2 hs2)
  have he6 : (Pi.single 6 1 : Vec 8 F) ∈ (sttScalarBlock : Submodule F (Vec 8 F)) := by
    intro j hj; fin_cases hj <;> simp
  have hBe6 : localSecond d (Pi.single 6 1) = 0 := by
    funext i; rw [localSecond_apply]; exact stt_local_b_e6 d h11 i.1 i.2
  let Φ := sttTriple (Pi.single 6 1) y1 y2
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hB := congrArg (localSecond d) hw
    rw [sttTriple_apply, map_add, map_add, map_smul, map_smul, map_smul, hBe6, smul_zero,
      zero_add, map_zero] at hB
    obtain ⟨h1, h2⟩ := hind _ _ hB
    rw [sttTriple_apply, h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hw
    have h0 : w 0 = 0 := by
      have := congrFun hw 6
      simpa using this
    funext k; fin_cases k <;> simp [h0, h1, h2]
  have hrange : finrank F (LinearMap.range Φ) = 3 := by
    rw [LinearMap.finrank_range_of_inj hΦinj]; simp
  have hle : LinearMap.range Φ ≤ sttScalarBlock := by
    rintro _ ⟨w, rfl⟩
    rw [sttTriple_apply]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he6)
      (Submodule.smul_mem _ _ hy1)) (Submodule.smul_mem _ _ hy2)
  obtain ⟨y, ⟨w, rfl⟩, hyK, hy0⟩ := stt_exists_mem_inf (by omega) (stt_finrank_K_ge d h11) hle
    (stt_K_le_scalarBlock d h11) finrank_scalarBlock
  refine ⟨_, hyK, hy0, fun t ht => ?_⟩
  have htI := stt_K_active_subset d hyK ht
  have hne := (mem_activeVectorLabels _ _ _).mp ht
  rw [stt_dot_triple, stt_local_b_e6 d h11 t htI] at hne
  by_contra hn
  rw [Finset.mem_union, not_or] at hn
  apply hne
  rw [hloc J1 y1 hs1 t htI hn.1, hloc J2 y2 hs2 t htI hn.2]
  ring

/-- Two independent output loss vectors on groups give an element of `K'` supported on the two
groups. -/
theorem stt_two_lossC_element (h11 : (canonicalLocal d).card = 11)
    {J1 J2 : Finset (canonicalLocal d)} (hJ1 : J1 ∈ formGroups (localForm d))
    (hJ2 : J2 ∈ formGroups (localForm d)) {v1 v2 : canonicalLocal d → F}
    (hv1 : v1 ∈ LinearMap.range (outputEvaluation (localOutput d)) ⊓ labelSupported J1)
    (hv2 : v2 ∈ LinearMap.range (outputEvaluation (localOutput d)) ⊓ labelSupported J2)
    (hind : ∀ a b : F, a • v1 + b • v2 = 0 → a = 0 ∧ b = 0) :
    ∃ ζ ∈ labelKernel d.c (canonicalExtras d), ζ ≠ 0 ∧
      activeVectorLabels d.c ζ ⊆ sttLabels d J1 ∪ sttLabels d J2 := by
  classical
  obtain ⟨⟨z1, rfl⟩, hs1⟩ := hv1
  obtain ⟨⟨z2, rfl⟩, hs2⟩ := hv2
  have hloc (J : Finset (canonicalLocal d)) (z : Vec 8 F)
      (hs : outputEvaluation (localOutput d) z ∈ labelSupported J) :
      ∀ i ∈ canonicalLocal d, i ∉ sttLabels d J → dot (d.c i) z = 0 := by
    intro i hi hn
    have := hs ⟨i, hi⟩ (fun hm => hn ((mem_sttLabels d J i).mpr ⟨hi, hm⟩))
    rwa [outputEvaluation_localOutput_apply] at this
  obtain ⟨ℓ1, hℓ1, hp1⟩ := group_proportional d hJ1
  obtain ⟨ℓ2, hℓ2, hp2⟩ := group_proportional d hJ2
  have hz1 := stt_group_covector_vectorCoBlock d _ ℓ1 hℓ1 hp1 z1 (hloc J1 z1 hs1)
  have hz2 := stt_group_covector_vectorCoBlock d _ ℓ2 hℓ2 hp2 z2 (hloc J2 z2 hs2)
  have he7 : (Pi.single 7 1 : Vec 8 F) ∈ (sttVectorCoBlock : Submodule F (Vec 8 F)) := by
    intro j hj; fin_cases hj <;> simp
  have hCe7 : outputEvaluation (localOutput d) (Pi.single 7 1) = 0 := by
    funext i; rw [outputEvaluation_localOutput_apply, stt_dot_single_right]
    exact stt_local_c7 d h11 i.1 i.2
  let Φ := sttTriple (Pi.single 7 1) z1 z2
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hB := congrArg (outputEvaluation (localOutput d)) hw
    rw [sttTriple_apply, map_add, map_add, map_smul, map_smul, map_smul, hCe7, smul_zero,
      zero_add, map_zero] at hB
    obtain ⟨h1, h2⟩ := hind _ _ hB
    rw [sttTriple_apply, h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hw
    have h0 : w 0 = 0 := by
      have := congrFun hw 7
      simpa using this
    funext k; fin_cases k <;> simp [h0, h1, h2]
  have hrange : finrank F (LinearMap.range Φ) = 3 := by
    rw [LinearMap.finrank_range_of_inj hΦinj]; simp
  have hle : LinearMap.range Φ ≤ sttVectorCoBlock := by
    rintro _ ⟨w, rfl⟩
    rw [sttTriple_apply]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he7)
      (Submodule.smul_mem _ _ hz1)) (Submodule.smul_mem _ _ hz2)
  obtain ⟨ζ, ⟨w, rfl⟩, hζK, hζ0⟩ := stt_exists_mem_inf (by omega) (stt_finrank_K'_ge d h11) hle
    (stt_K'_le_vectorCoBlock d h11) finrank_vectorCoBlock
  refine ⟨_, hζK, hζ0, fun t ht => ?_⟩
  have htI := stt_K'_active_subset d hζK ht
  have hne := (mem_activeVectorLabels _ _ _).mp ht
  rw [stt_dot_triple, stt_dot_single_right, stt_local_c7 d h11 t htI] at hne
  by_contra hn
  rw [Finset.mem_union, not_or] at hn
  apply hne
  rw [hloc J1 z1 hs1 t htI hn.1, hloc J2 z2 hs2 t htI hn.2]
  ring

theorem stt_lossB_le_one (h11 : (canonicalLocal d).card = 11) {J : Finset (canonicalLocal d)}
    (hJ : J ∈ formGroups (localForm d)) : galeLossB (localSecond d) J ≤ 1 := by
  by_contra hlt
  obtain ⟨v1, hv1, v2, hv2, hind⟩ := stt_exists_independent_pair _ (show 2 ≤ finrank F
    (LinearMap.range (localSecond d) ⊓ labelSupported J : Submodule F _) by unfold galeLossB at hlt; omega)
  obtain ⟨y, hyK, hy0, hact⟩ := stt_two_lossB_element d h11 hJ hJ hv1 hv2 hind
  have h6 := stt_K_activity d h11 hyK hy0
  have hc := Finset.card_le_card hact
  rw [Finset.union_self, card_sttLabels] at hc
  have := group_card_le_three d h11 hJ
  omega

theorem stt_lossC_le_one (h11 : (canonicalLocal d).card = 11) {J : Finset (canonicalLocal d)}
    (hJ : J ∈ formGroups (localForm d)) : galeLossC (localOutput d) J ≤ 1 := by
  by_contra hlt
  obtain ⟨v1, hv1, v2, hv2, hind⟩ := stt_exists_independent_pair _ (show 2 ≤ finrank F
    (LinearMap.range (outputEvaluation (localOutput d)) ⊓ labelSupported J : Submodule F _) by
      unfold galeLossC at hlt; omega)
  obtain ⟨ζ, hζK, hζ0, hact⟩ := stt_two_lossC_element d h11 hJ hJ hv1 hv2 hind
  have h6 := stt_K'_activity d h11 hζK hζ0
  have hc := Finset.card_le_card hact
  rw [Finset.union_self, card_sttLabels] at hc
  have := group_card_le_three d h11 hJ
  omega

theorem stt_exists_nonzero_of_pos {ι : Type*} [Fintype ι] (V0 : Submodule F (ι → F))
    (h : 1 ≤ finrank F V0) : ∃ v ∈ V0, v ≠ 0 := by
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := V0)).mp (by omega)
  exact ⟨v.1, v.2, fun h => hv (Subtype.ext h)⟩

/-- Two distinct groups both with losses on both sides are impossible. -/
theorem stt_two_groups_both_losses (h11 : (canonicalLocal d).card = 11)
    {J K : Finset (canonicalLocal d)} (hJ : J ∈ formGroups (localForm d))
    (hK : K ∈ formGroups (localForm d)) (hJK : J ≠ K)
    (hBJ : 1 ≤ galeLossB (localSecond d) J) (hBK : 1 ≤ galeLossB (localSecond d) K)
    (hCJ : 1 ≤ galeLossC (localOutput d) J) (hCK : 1 ≤ galeLossC (localOutput d) K) : False := by
  have hdisj := formGroups_disjoint (localForm_ne_zero d) hJ hK hJK
  obtain ⟨v1, hv1, hv10⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossB at hBJ; exact hBJ)
  obtain ⟨v2, hv2, hv20⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossB at hBK; exact hBK)
  obtain ⟨y, hyK, hy0, hyact⟩ := stt_two_lossB_element d h11 hJ hK hv1 hv2
    (stt_disjoint_support_independent hdisj hv1.2 hv2.2 hv10 hv20)
  obtain ⟨w1, hw1, hw10⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossC at hCJ; exact hCJ)
  obtain ⟨w2, hw2, hw20⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossC at hCK; exact hCK)
  obtain ⟨ζ, hζK, hζ0, hζact⟩ := stt_two_lossC_element d h11 hJ hK hw1 hw2
    (stt_disjoint_support_independent hdisj hw1.2 hw2.2 hw10 hw20)
  have hS : sttLabels d J ∪ sttLabels d K ⊆ canonicalLocal d :=
    Finset.union_subset (sttLabels_subset d J) (sttLabels_subset d K)
  have h6 := stt_K_activity d h11 hyK hy0
  have hcard := Finset.card_le_card hyact
  have hdisjL : Disjoint (sttLabels d J) (sttLabels d K) := by
    rw [sttLabels, sttLabels]; exact Finset.disjoint_map _ |>.mpr hdisj
  rw [Finset.card_union_of_disjoint hdisjL, card_sttLabels, card_sttLabels] at hcard
  have h3J := group_card_le_three d h11 hJ
  have h3K := group_card_le_three d h11 hK
  have hS6 : (sttLabels d J ∪ sttLabels d K).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisjL, card_sttLabels, card_sttLabels]; omega
  exact stt_pencils_six_obstruction d h11 _ hS hS6 hyK hy0 hyact hζK hζ0 hζact

/-- At most one group has a second-input loss, of size one. -/
theorem stt_sum_lossB_le_one [Infinite F] (h11 : (canonicalLocal d).card = 11) :
    ∑ J ∈ formGroups (localForm d), galeLossB (localSecond d) J ≤ 1 := by
  by_contra hlt
  rcases sum_ge_two_cases (formGroups (localForm d)) (fun J => galeLossB (localSecond d) J) (by omega) with ⟨J, hJ, h2⟩ | ⟨J, hJ, K, hK, hJK, h1, h2⟩
  · have := stt_lossB_le_one d h11 hJ; omega
  · have hdisj := formGroups_disjoint (localForm_ne_zero d) hJ hK hJK
    obtain ⟨v1, hv1, hv10⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossB at h1; exact h1)
    obtain ⟨v2, hv2, hv20⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossB at h2; exact h2)
    obtain ⟨y, hyK, hy0, hyact⟩ := stt_two_lossB_element d h11 hJ hK hv1 hv2
      (stt_disjoint_support_independent hdisj hv1.2 hv2.2 hv10 hv20)
    have h6 := stt_K_activity d h11 hyK hy0
    have hu := Finset.card_union_le (sttLabels d J) (sttLabels d K)
    rw [card_sttLabels, card_sttLabels] at hu
    have h3J := group_card_le_three d h11 hJ
    have h3K := group_card_le_three d h11 hK
    have hJ3 : J.card = 3 := by have := Finset.card_le_card hyact; omega
    have hK3 : K.card = 3 := by have := Finset.card_le_card hyact; omega
    have sJ := stt_group_sylvester d h11 hJ
    have sK := stt_group_sylvester d h11 hK
    have bJ := stt_lossB_le_one d h11 hJ
    have bK := stt_lossB_le_one d h11 hK
    exact stt_two_groups_both_losses d h11 hJ hK hJK h1 h2 (by omega) (by omega)

/-- At most one group has an output loss, of size one. -/
theorem stt_sum_lossC_le_one [Infinite F] (h11 : (canonicalLocal d).card = 11) :
    ∑ J ∈ formGroups (localForm d), galeLossC (localOutput d) J ≤ 1 := by
  by_contra hlt
  rcases sum_ge_two_cases (formGroups (localForm d)) (fun J => galeLossC (localOutput d) J) (by omega) with ⟨J, hJ, h2⟩ | ⟨J, hJ, K, hK, hJK, h1, h2⟩
  · have := stt_lossC_le_one d h11 hJ; omega
  · have hdisj := formGroups_disjoint (localForm_ne_zero d) hJ hK hJK
    obtain ⟨v1, hv1, hv10⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossC at h1; exact h1)
    obtain ⟨v2, hv2, hv20⟩ := stt_exists_nonzero_of_pos _ (by unfold galeLossC at h2; exact h2)
    obtain ⟨ζ, hζK, hζ0, hζact⟩ := stt_two_lossC_element d h11 hJ hK hv1 hv2
      (stt_disjoint_support_independent hdisj hv1.2 hv2.2 hv10 hv20)
    have h6 := stt_K'_activity d h11 hζK hζ0
    have hu := Finset.card_union_le (sttLabels d J) (sttLabels d K)
    rw [card_sttLabels, card_sttLabels] at hu
    have h3J := group_card_le_three d h11 hJ
    have h3K := group_card_le_three d h11 hK
    have hJ3 : J.card = 3 := by have := Finset.card_le_card hζact; omega
    have hK3 : K.card = 3 := by have := Finset.card_le_card hζact; omega
    have sJ := stt_group_sylvester d h11 hJ
    have sK := stt_group_sylvester d h11 hK
    have cJ := stt_lossC_le_one d h11 hJ
    have cK := stt_lossC_le_one d h11 hK
    exact stt_two_groups_both_losses d h11 hJ hK hJK (by omega) (by omega) h1 h2

end Canonical

end OctonionRank
