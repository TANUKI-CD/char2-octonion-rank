import OctonionRank.LowerBound.SingularThreeTangentSelection
import OctonionRank.LowerBound.TangentSupportBound
import OctonionRank.LowerBound.PairedPencilContraction
import OctonionRank.LowerBound.SixWiseFlatQualification

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

omit [CharP F 2] [IsAlgClosed F] in
private theorem normals_of_singular_labelKernel (hS : ZornSixWise d)
    (S : Finset (Fin 18)) (hS4 : S.card = 4) (hNull : TotallySingular (labelKernel d.a S)) :
    labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S = labelKernel d.a S := by
  let U := labelKernel d.a S
  let W := labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S
  have hA := finrank_labelSpan_eq_card d.a (fun I hI => (hS I hI).1)
    (S := S) (by omega)
  have hk := labelKernel_finrank d.a S
  have hu : finrank F U = 4 := by change finrank F (labelKernel d.a S) = 4; omega
  have hU : U ≤ zornPolarComplement U := by
    intro x hx y hy
    change zornPolar y x = 0
    rw [← zornNorm_polar, hNull _ hx, hNull _ hy, hNull _ (U.add_mem hy hx)]
    ring
  have hdim := zorn_polar_complement_dimension U
  have hEq : U = zornPolarComplement U := Submodule.eq_of_le_of_finrank_eq hU (by omega)
  have hw : finrank F W = 4 := by
    have hi : Function.Injective (polarDualCoordinatesLinear (F := F)) :=
      Function.LeftInverse.injective polarDualCoordinates_involutive
    have he := (Submodule.equivMapOfInjective polarDualCoordinatesLinear hi
      (labelSpan (F := F) d.a S)).finrank_eq
    rw [map_labelSpan] at he
    change finrank F (labelSpan (F := F) d.a S) = finrank F W at he
    omega
  apply Submodule.eq_of_le_of_finrank_eq _ (hw.trans hu.symm)
  rw [hEq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩ x hx
  change zornPolar x (polarDualCoordinates (d.a j)) = 0
  rw [zornPolar_symm, ← dot_polarDualCoordinates]
  exact (mem_labelKernel _ _ _).mp hx j hj

omit [CharP F 2] [IsAlgClosed F] in
private theorem mul_zero_on_second_annihilator (y : Vec 8 F)
    {x : Vec 8 F} (hx : x ∈ labelKernel d.a (activeVectorLabels d.b y)) : zorn x y = 0 := by
  rw [zorn_sum_dyads d]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ activeVectorLabels d.b y
  · rw [(mem_labelKernel _ _ _).mp hx i hi, zero_mul, zero_smul]
  · rw [show dot (d.b i) y = 0 from by simpa [mem_activeVectorLabels] using hi,
      mul_zero, zero_smul]

omit [CharP F 2] [IsAlgClosed F] in
private theorem short_third_annihilator_singular (z : Vec 8 F) (hz : z ≠ 0) :
    TotallySingular (labelKernel d.a (activeVectorLabels d.c z)) := by
  intro x hx
  by_contra hxN
  have h (y : Vec 8 F) : dot (zorn x y) z = 0 := by
    rw [zorn_dot_expand d]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ activeVectorLabels d.c z
    · rw [(mem_labelKernel _ _ _).mp hx i hi, zero_mul, zero_mul]
    · rw [show dot (d.c i) z = 0 from by simpa [mem_activeVectorLabels] using hi, mul_zero]
  have hzero : ∀ u, dot u z = 0 := by
    intro u
    obtain ⟨v, hv⟩ := (zornLeftEquiv x hxN).surjective u
    change zorn x v = u at hv
    rw [← hv]
    exact h v
  apply hz
  funext i
  simpa [dot, Pi.single_apply] using hzero (Pi.single i 1)

/-- A four-active second input would give a forbidden tangent restriction.
The choice of the omitted label keeps the tangent pole out of the
annihilator of every four-active third input. -/
theorem zorn_no_second_short (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {y : Vec 8 F} (hy : y ≠ 0) (hy4 : (activeVectorLabels d.b y).card = 4) : False := by
  classical
  let S := activeVectorLabels d.b y
  let n (i : Fin 18) := polarDualCoordinates (d.a i)
  have hS4 : S.card = 4 := hy4
  have hSingS : TotallySingular (labelKernel d.a S) := fun _ hx =>
    zornNorm_eq_zero_of_mul_eq_zero_left hy (mul_zero_on_second_annihilator d y hx)
  have hNormS := normals_of_singular_labelKernel d hS S hS4 hSingS
  obtain ⟨t, htS, htThird⟩ : ∃ t ∈ S, ∀ z : Vec 8 F, z ≠ 0 →
      (activeVectorLabels d.c z).card = 4 → t ∈ activeVectorLabels d.c z := by
    by_cases h : ∃ z : Vec 8 F, z ≠ 0 ∧ (activeVectorLabels d.c z).card = 4
    · obtain ⟨z, hz, hz4⟩ := h
      have hmeet := (zorn_short_second_third_meet d hS hy hz hy4 hz4).1
      change (S ∩ activeVectorLabels d.c z).card = 1 at hmeet
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hmeet]; decide :
        0 < (S ∩ activeVectorLabels d.c z).card)
      refine ⟨t, (Finset.mem_inter.mp ht).1, ?_⟩
      intro z' hz' hz'4
      obtain ⟨s, rfl⟩ := zorn_third_four_active_unique d hN hz hz4 hz'4
      have hs : s ≠ 0 := fun hh => hz' (by rw [hh, zero_smul])
      rw [activeVectorLabels_smul d.c hs]
      exact (Finset.mem_inter.mp ht).2
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨t, ht, fun z hz hz4 => (h ⟨z, hz, hz4⟩).elim⟩
  let J := S.erase t
  let D := labelSpan (F := F) n J
  have hJ : J.card = 3 := by rw [Finset.card_erase_of_mem htS, hS4]
  have hDi : D ≤ labelKernel d.a S := by
    rw [← hNormS]
    exact labelSpan_mono n (Finset.erase_subset _ _)
  have hSingD : TotallySingular D := fun _ hx => hSingS _ (hDi hx)
  have hinj : Function.Injective (polarDualCoordinatesLinear (F := F)) :=
    Function.LeftInverse.injective polarDualCoordinates_involutive
  have hnormdim (I : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) n I) = finrank F (labelSpan (F := F) d.a I) := by
    have h := (Submodule.equivMapOfInjective polarDualCoordinatesLinear hinj
      (labelSpan (F := F) d.a I)).finrank_eq
    rw [map_labelSpan] at h
    exact h.symm
  have hA (I : Finset (Fin 18)) (hI : I.card = 6) := (hS I hI).1
  have hD : finrank F D = 3 := by
    rw [show D = labelSpan (F := F) n J from rfl, hnormdim J,
      finrank_labelSpan_eq_card d.a hA (by omega : J.card ≤ 6), hJ]
  have hnt : n t ∉ D := by
    intro hh
    have hspan : labelSpan (F := F) n S ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      by_cases hit : i = t
      · rwa [hit]
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨hit, hi⟩, rfl⟩
    have hdim := Submodule.finrank_mono hspan
    rw [hnormdim, finrank_labelSpan_eq_card d.a hA (by omega : S.card ≤ 6), hS4, hD] at hdim
    omega
  have havoid (x : Vec 8 F) (hx : x ∈ D) (hx0 : x ≠ 0) (z : Vec 8 F) (hz : z ≠ 0)
      (hz4 : (activeVectorLabels d.c z).card = 4) :
      x ∉ labelKernel d.a (activeVectorLabels d.c z) := by
    let T := activeVectorLabels d.c z
    intro hxT
    have htT : t ∈ T := htThird z hz hz4
    have hNormT := normals_of_singular_labelKernel d hS T hz4
      (short_third_annihilator_singular d z hz)
    have hntS : n t ∈ labelKernel d.a S := by
      rw [← hNormS]
      exact Submodule.subset_span ⟨t, htS, rfl⟩
    have hntT : n t ∈ labelKernel d.a T := by
      rw [← hNormT]
      exact Submodule.subset_span ⟨t, htT, rfl⟩
    have hUnion {v : Vec 8 F} (hvS : v ∈ labelKernel d.a S) (hvT : v ∈ labelKernel d.a T) :
        v ∈ labelKernel d.a (S ∪ T) := by
      apply (mem_labelKernel _ _ _).mpr
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact (mem_labelKernel _ _ _).mp hvS k hk
      · exact (mem_labelKernel _ _ _).mp hvT k hk
    have hk := labelKernel_finrank d.a (S ∪ T)
    have h7 := (zorn_short_second_third_meet d hS hy hz hy4 hz4).2
    change 7 ≤ finrank F (labelSpan (F := F) d.a (S ∪ T)) at h7
    obtain ⟨s, hs⟩ := eq_smul_of_finrank_le_one (by omega :
      finrank F (labelKernel d.a (S ∪ T)) ≤ 1)
      (hUnion hntS hntT) (hUnion (hDi hx) hxT) (fun he => hnt (he ▸ D.zero_mem))
    have hs0 : s ≠ 0 := by
      intro h
      exact hx0 (by rw [hs, h, zero_smul])
    apply hnt
    have h := D.smul_mem s⁻¹ hx
    rwa [hs, smul_smul, inv_mul_cancel₀ hs0, one_smul] at h
  obtain ⟨i, j, hij, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩, x, hxD, p, q, hx0,
    hDpair, ⟨hxi, hxj⟩, ⟨hpi, hpj⟩, ⟨hqi, hqj⟩, hpq⟩ :=
    tangent_selection_from_singular_three d.a (fun _ hu => by
      obtain ⟨k, hk⟩ := zorn_first_factors_separate d hu
      exact ⟨k, by rwa [dot_polarDualCoordinates]⟩) D hD hSingD
  have hiS : i ∉ S := fun hi => hui ((mem_labelKernel _ _ _).mp (hDi hu) i hi)
  have hjS : j ∉ S := fun hj => hvj ((mem_labelKernel _ _ _).mp (hDi hv) j hj)
  let R := insert i (insert j J)
  have hR : R.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hJ]
    · exact fun hi => hjS (Finset.erase_subset _ _ hi)
    · exact fun hi => (Finset.mem_insert.mp hi).elim hij
        (fun hi => hiS (Finset.erase_subset _ _ hi))
  have htR : t ∉ R := by
    intro hh
    simp only [R, Finset.mem_insert] at hh
    rcases hh with hh | hh | hh
    · exact hiS (hh ▸ htS)
    · exact hjS (hh ▸ htS)
    · exact Finset.notMem_erase t S hh
  have hAnn {w : Vec 8 F} (hi : dot (d.a i) w = 0) (hj : dot (d.a j) w = 0)
      (h : ∀ v ∈ D, zornPolar v w = 0) : w ∈ labelKernel d.a R := by
    apply (mem_labelKernel _ _ _).mpr
    intro k hk
    simp only [R, Finset.mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · exact hi
    · exact hj
    · rw [dot_polarDualCoordinates]
      exact h _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hxR := hAnn hxi hxj (fun a ha => by
    rw [← zornNorm_polar, hSingD _ (D.add_mem ha hxD), hSingD _ ha, hSingD _ hxD]
    ring)
  have hpR := hAnn hpi hpj (fun v hv => (hDpair v hv).1)
  have hqR := hAnn hqi hqj (fun v hv => (hDpair v hv).2)
  have hxN := hSingD x hxD
  let I := activeLabels d x
  have hdis : Disjoint I S := Finset.disjoint_left.mpr
    (fun i hi hS => (mem_activeLabels d x i).mp hi ((mem_labelKernel _ _ _).mp (hDi hxD) i hS))
  have hI : I.card ≤ 12 := by
    have hsub : I ⊆ (insert i (insert j S))ᶜ := by
      intro k hk
      apply Finset.mem_compl.mpr
      intro hh
      simp only [Finset.mem_insert] at hh
      rcases hh with hh | hh | hh
      · rw [hh] at hk
        exact (mem_activeLabels d x i).mp hk hxi
      · rw [hh] at hk
        exact (mem_activeLabels d x j).mp hk hxj
      · exact Finset.disjoint_left.mp hdis hk hh
    have hh := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem hjS, hS4] at hh
    · omega
    · exact fun h => (Finset.mem_insert.mp h).elim hij hiS
  have hI₁ : 11 ≤ I.card := by
    by_contra! h
    rcases zorn_null_first_card_four_or_ten d hS hN hx0 hxN
      (show (activeLabels d x).card ≤ 10 from by change I.card ≤ 10; omega) with h4 | h10
    · have hm := (zorn_short_first_second_meet d hS hx0 hy h4 hy4).1
      change (I ∩ S).card = 1 at hm
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at hm
      simp at hm
    · obtain ⟨z, hz, hz4, hzDis⟩ := (zorn_ten_active_first_opposing_shorts d hS hN hx0 hxN h10).2
      apply havoid x hxD hx0 z hz hz4
      exact (mem_labelKernel _ _ _).mpr fun k hk => by
        by_contra hn
        exact Finset.disjoint_left.mp hzDis ((mem_activeLabels _ _ _).mpr hn) hk
  have hC : labelSpan (F := F) d.c I = ⊤ := by
    by_contra h
    have hlt := Submodule.finrank_lt h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
    have hk := labelKernel_finrank d.c I
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := labelKernel d.c I) (by
      intro hb
      rw [hb, finrank_bot] at hk
      omega)
    have hd : Disjoint I (activeVectorLabels d.c z) := Finset.disjoint_left.mpr
      (fun k hk h' => (mem_activeVectorLabels _ _ _).mp h' ((mem_labelKernel _ _ _).mp hz k hk))
    have h7 := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd.symm⟩)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at h7
    have hzN := zorn_third_null_of_card_lt d (z := z) (by omega)
    have hz4 := zorn_sixWise_null_third_card d hS hz0 hzN (by omega)
    apply havoid x hxD hx0 z hz0 hz4
    exact (mem_labelKernel _ _ _).mpr fun k hk => by
      by_contra hne
      exact Finset.disjoint_left.mp hd ((mem_activeLabels _ _ _).mpr hne) hk
  have hB : finrank F (labelSpan (F := F) d.b I) = 7 := by
    have hlo := seven_le_finrank_of_noTenFlat d.b (fun K hK => (hN K hK).2.1)
      (S := I) (by omega)
    have hk := labelKernel_finrank d.b I
    have hyK : y ∈ labelKernel d.b I := (mem_labelKernel _ _ _).mpr fun k hk => by
      by_contra hne
      exact Finset.disjoint_left.mp hdis hk ((mem_activeVectorLabels _ _ _).mpr hne)
    have hd : 0 < finrank F (labelKernel d.b I) := by
      apply Nat.pos_of_ne_zero
      intro h
      have hb := Submodule.finrank_eq_zero.mp h
      rw [hb] at hyK
      exact hy ((Submodule.mem_bot F).mp hyK)
    omega
  have htI : t ∉ I := fun h => Finset.disjoint_left.mp hdis h htS
  have htOut : zorn (zornConjugate x) (d.c t) = 0 := by
    obtain ⟨w, hw, hwt⟩ : ∃ w ∈ labelKernel d.a R, dot (d.a t) w ≠ 0 := by
      by_contra! h
      have hle : labelKernel d.a R ≤ labelKernel d.a (insert t R) := by
        intro v hv
        apply (mem_labelKernel _ _ _).mpr
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact h _ hv
        · exact (mem_labelKernel _ _ _).mp hv _ hk
      have hL := Submodule.finrank_mono hle
      have hR6 : (insert t R).card = 6 := by rw [Finset.card_insert_of_notMem htR, hR]
      have hr := labelKernel_finrank d.a R
      have ht := labelKernel_finrank d.a (insert t R)
      rw [finrank_labelSpan_eq_card d.a hA (by omega : R.card ≤ 6), hR] at hr
      rw [hA _ hR6] at ht
      omega
    have hxw : zornPolar x w = 0 := by
      have hle : D ≤ (zornPolarForm w).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, hk, rfl⟩
        change zornPolar w (n k) = 0
        rw [zornPolar_symm, ← dot_polarDualCoordinates]
        exact (mem_labelKernel _ _ _).mp hw k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))
      rw [zornPolar_symm]
      exact hle hxD
    have hxy0 := mul_zero_on_second_annihilator d y (hDi hxD)
    have hwy : zorn w y = (dot (d.a t) w * dot (d.b t) y) • d.c t := by
      rw [zorn_sum_dyads d]
      apply Finset.sum_eq_single t
      · intro k _ hkt
        by_cases hkS : k ∈ S
        · have hkR : k ∈ R := Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkt, hkS⟩))
          rw [(mem_labelKernel _ _ _).mp hw k hkR, zero_mul, zero_smul]
        · rw [show dot (d.b k) y = 0 by simpa [S, mem_activeVectorLabels] using hkS,
            mul_zero, zero_smul]
      · simp
    have hpol := zorn_polarized_composition x w y
    rw [hxw, zero_smul, hxy0, zorn_zero_right, add_zero, hwy, zorn_smul_right] at hpol
    exact (smul_eq_zero.mp hpol).resolve_left
      (mul_ne_zero hwt ((mem_activeVectorLabels _ _ _).mp htS))
  exact tangent_support_bound_with_one_kernel d R hR hx0 hxN hxR hpR hqR
    (hDpair x hxD).1 (hDpair x hxD).2 hpq hB hC t htR htI htOut

end SixWiseFlat
end OctonionRank
