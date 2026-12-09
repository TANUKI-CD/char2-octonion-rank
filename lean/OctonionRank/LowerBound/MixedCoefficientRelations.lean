import OctonionRank.LowerBound.NoShortSupport
import OctonionRank.LowerBound.GaleOverlap
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- The first covector obtained by pairing the conjugate left slice against
one input covector and one output vector. -/
def mixedCoefficient (b : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F :=
  polarDualCoordinatesLinear.comp
    (zornConjugateLinear.comp ((zornLeft (polarDualCoordinates b)).comp zornConjugateLinear))

theorem dot_mixedCoefficient (b c x : Vec 8 F) :
    dot (mixedCoefficient b c) x = dot b (zorn (zornConjugate x) c) := by
  change dot (polarDualCoordinates (zornConjugate (zorn (polarDualCoordinates b)
    (zornConjugate c)))) x = _
  rw [dot_polarDualCoordinates]
  simp [zornPolar, dot, polarDualCoordinates, zornConjugate, zorn, Fin.sum_univ_succ]
  ring

theorem mixedCoefficient_sub (b b' : Vec 8 F) (s : F) :
    mixedCoefficient (b - s • b') = mixedCoefficient b - s • mixedCoefficient b' := by
  apply LinearMap.ext
  intro c
  funext x
  change polarDualCoordinates (zornConjugate (zorn (polarDualCoordinates (b - s • b'))
      (zornConjugate c))) x =
    (polarDualCoordinates (zornConjugate (zorn (polarDualCoordinates b) (zornConjugate c))) -
      s • polarDualCoordinates (zornConjugate (zorn (polarDualCoordinates b')
        (zornConjugate c)))) x
  fin_cases x <;> simp [polarDualCoordinates, zornConjugate, zorn] <;> ring

private def mixedOutputEquiv : Vec 8 F ≃ₗ[F] Vec 8 F :=
  LinearEquiv.ofLinearMap (polarDualCoordinatesLinear.comp zornConjugateLinear)
    (zornConjugateLinear.comp polarDualCoordinatesLinear)
    (by apply LinearMap.ext; intro x; change polarDualCoordinates (zornConjugate (zornConjugate
          (polarDualCoordinates x))) = x
        rw [zornConjugate_involutive, polarDualCoordinates_involutive])
    (by apply LinearMap.ext; intro x; change zornConjugate (polarDualCoordinates (polarDualCoordinates
          (zornConjugate x))) = x
        rw [polarDualCoordinates_involutive, zornConjugate_involutive])

theorem finrank_mixedCoefficient_range (b : Vec 8 F) (hb : b ≠ 0) :
    finrank F (mixedCoefficient b).range = 4 ∨
      finrank F (mixedCoefficient b).range = 8 := by
  have hsurj : Function.Surjective (zornConjugateLinear (F := F)) := by
    intro x
    exact ⟨zornConjugate x, zornConjugate_involutive x⟩
  have heq : (mixedCoefficient b).range =
      (zornLeft (polarDualCoordinates b)).range.map
        (mixedOutputEquiv (F := F)).toLinearMap := by
    change (mixedOutputEquiv.toLinearMap.comp
        ((zornLeft (polarDualCoordinates b)).comp zornConjugateLinear)).range = _
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]
  rw [heq, LinearEquiv.finrank_map_eq]
  by_cases h : zornNorm (polarDualCoordinates b) = 0
  · left
    exact zornLeft_four_at_null (fun hz => hb (by
      rw [← polarDualCoordinates_involutive b, hz]
      simp [polarDualCoordinates])) h
  · right
    have htop : (zornLeft (polarDualCoordinates b)).range = ⊤ :=
      LinearMap.range_eq_top.mpr (zornLeftEquiv (polarDualCoordinates b) h).surjective
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem scalar_of_eigenlabels {E : Type*} [AddCommGroup E] [Module F E]
    [Module.Finite F E] (hDim : finrank F E = 6) (f : End F E)
    (v : Fin 18 → E) (I : Finset (Fin 18)) (hI : I.card = 16) (μ : Fin 18 → F)
    (hv : ∀ j ∈ I, v j ≠ 0) (he : ∀ j ∈ I, f (v j) = μ j • v j)
    (hEight : ∀ J ⊆ I, 8 ≤ J.card → 5 ≤ finrank F (labelSpan (F := F) v J))
    (hNine : ∀ J ⊆ I, 9 ≤ J.card → labelSpan (F := F) v J = ⊤) :
    ∃ s : F, f = s • LinearMap.id := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let J := I.filter fun j => μ j = μ i
  let K := I \ J
  let U := f.eigenspace (μ i)
  let W := ⨆ s ∈ ({μ i} : Set F)ᶜ, f.eigenspace s
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hKI : K ⊆ I := Finset.sdiff_subset
  have hU : labelSpan v J ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨hjI, hji⟩ := Finset.mem_filter.mp hj
    exact End.mem_eigenspace_iff.mpr (by simpa [hji] using he j hjI)
  have hW : labelSpan v K ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨hjI, hjJ⟩ := Finset.mem_sdiff.mp hj
    have hne : μ j ≠ μ i := fun h => hjJ (Finset.mem_filter.mpr ⟨hjI, h⟩)
    exact (show f.eigenspace (μ j) ≤ W from le_iSup₂_of_le (μ j) hne le_rfl)
      (End.mem_eigenspace_iff.mpr (he j hjI))
  have hdis : Disjoint U W :=
    f.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  by_cases hJ : 9 ≤ J.card
  · have htop : U = ⊤ := by
      rw [hNine J hJI hJ] at hU
      exact top_le_iff.mp hU
    refine ⟨μ i, ?_⟩
    apply LinearMap.ext
    intro w
    have hw : w ∈ U := by rw [htop]; exact Submodule.mem_top
    exact End.mem_eigenspace_iff.mp hw
  · have hK : ¬ 9 ≤ K.card := by
      intro hK
      rw [hNine K hKI hK] at hW
      have hiU : v i ∈ U := End.mem_eigenspace_iff.mpr (he i hi)
      exact hv i hi (Submodule.disjoint_def.mp hdis _ hiU (hW Submodule.mem_top))
    have hcard : K.card + J.card = I.card := Finset.card_sdiff_add_card_eq_card hJI
    have hj8 := hEight J hJI (by omega)
    have hk8 := hEight K hKI (by omega)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hdis.eq_bot, finrank_bot, add_zero] at hsum
    have hub := Submodule.finrank_mono hU
    have hwb := Submodule.finrank_mono hW
    have htop := Submodule.finrank_le (U ⊔ W)
    omega

private theorem labelSpan_pair (v : Fin 18 → Vec 8 F) (i j : Fin 18) :
    labelSpan (F := F) v {i, j} = Submodule.span F {v i, v j} := by
  simp [labelSpan]

private theorem singleton_finrank_le (v : Vec 8 F) :
    finrank F (Submodule.span F {v}) ≤ 1 := by
  by_cases h : v = 0
  · rw [h, Submodule.span_zero_singleton, finrank_bot]
    decide
  · rw [finrank_span_singleton h]

private theorem mixedCoefficient_isBijective
    (a b c : Fin 18 → Vec 8 F)
    (hA : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) a I) = 6)
    (hC : ∀ I : Finset (Fin 18), 11 ≤ I.card → labelSpan (F := F) c I = ⊤)
    (hm : ∀ i j, mixedCoefficient (b i) (c j) ∈ labelSpan (F := F) a {i, j})
    (i : Fin 18) (hbi : b i ≠ 0) : Function.Bijective (mixedCoefficient (b i)) := by
  classical
  let M := mixedCoefficient (b i)
  rcases finrank_mixedCoefficient_range (b i) hbi with h4 | h8
  · change finrank F M.range = 4 at h4
    let L := Submodule.span F {a i}
    let I : Finset (Fin 18) := Finset.univ.filter fun j => M (c j) ∉ L
    have hiL : a i ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hsmall : ∀ j ∈ I, a j ∈ M.range ⊔ L := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp (labelSpan_pair a i j ▸ hm i j)
      have ht : t ≠ 0 := by
        intro ht
        apply hj'
        rw [← hst, ht, zero_smul, add_zero]
        exact L.smul_mem s hiL
      have hmem : M (c j) - s • a i ∈ M.range ⊔ L :=
        (M.range ⊔ L).sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
          (Submodule.mem_sup_right (L.smul_mem s hiL))
      rw [← hst, add_sub_cancel_left] at hmem
      simpa [smul_smul, inv_mul_cancel₀ ht] using (M.range ⊔ L).smul_mem t⁻¹ hmem
    have hcI : I.card ≤ 5 := by
      by_contra! hcI
      obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hcI
      have hle : labelSpan (F := F) a J ≤ M.range ⊔ L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        exact hsmall j (hJI hj)
      have hlow := Submodule.finrank_mono hle
      have hu := Submodule.finrank_add_le_finrank_add_finrank M.range L
      have hL : finrank F L ≤ 1 := singleton_finrank_le _
      rw [hA J hJ] at hlow
      omega
    let J := Finset.univ \ I
    have hcard : J.card + I.card = 18 := by
      simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    have hle : labelSpan (F := F) (fun j => M (c j)) J ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      by_contra hn
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    rw [← map_labelSpan, hC J (by omega), Submodule.map_top] at hle
    have hl := Submodule.finrank_mono hle
    have hL : finrank F L ≤ 1 := singleton_finrank_le _
    omega
  · have htop : M.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [show finrank F M.range = 8 from h8]
      simp [Module.finrank_fintype_fun_eq_card]
    have hs := LinearMap.range_eq_top.mp htop
    exact ⟨(LinearMap.injective_iff_surjective (f := M)).mpr hs, hs⟩

/-- The mixed covector relations force two distinct right multiplications to
agree up to scale modulo a two-space, contradicting their slice ranks. -/
theorem mixed_coefficients_impossible [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    (hm : ∀ i j, mixedCoefficient (d.b i) (d.c j) ∈ labelSpan (F := F) d.a {i, j}) :
    False := by
  classical
  have ha6 (I : Finset (Fin 18)) (hI : I.card = 6) :=
    (hS I hI).1
  have hc11 (I : Finset (Fin 18)) (hI : 11 ≤ I.card) :=
    (eleven_spans_of_no_short d hS hShort hI).2.2
  have hM (i : Fin 18) : Function.Bijective (mixedCoefficient (d.b i)) := by
    apply mixedCoefficient_isBijective d.a d.b d.c ha6 hc11 hm i
    have h := finrank_labelSpan_eq_card d.b (fun I hI => (hS I hI).2.1)
      (S := {i}) (by simp)
    intro hz
    have hs : labelSpan (F := F) d.b {i} = Submodule.span F {d.b i} := by
      simp [labelSpan]
    rw [hs] at h
    have h' : (0 : ℕ) = 1 := by
      calc
        0 = finrank F (⊥ : Submodule F (Vec 8 F)) := by rw [finrank_bot]
        _ = finrank F (Submodule.span F {d.b i}) := by rw [hz, Submodule.span_zero_singleton]
        _ = 1 := h
    exact (by decide : (0 : ℕ) ≠ 1) h'
  let M (i : Fin 18) := LinearEquiv.ofBijective (mixedCoefficient (d.b i)) (hM i)
  let D : Finset (Fin 18) := {0, 1}
  have hD : D.card = 2 := by decide
  let A := labelSpan (F := F) d.a D
  let C := labelSpan (F := F) d.c D
  have hA : finrank F A = 2 := by
    rw [finrank_labelSpan_eq_card d.a ha6 (S := D) (by omega), hD]
  have hC : finrank F C = 2 := by
    rw [finrank_labelSpan_eq_card d.c (fun I hI => (hS I hI).2.2)
      (S := D) (by omega), hD]
  have hmap (i : Fin 18) (hi : i ∈ D) : C.map (M i).toLinearMap = A := by
    have hle : C.map (M i).toLinearMap ≤ A := by
      rw [show C = labelSpan (F := F) d.c D from rfl, map_labelSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hij : ({i, j} : Finset (Fin 18)) ⊆ D := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hi
        · obtain rfl := Finset.mem_singleton.mp hl
          exact hj
      exact labelSpan_mono d.a hij (hm i j)
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearEquiv.finrank_map_eq, hC, hA]
  let e := Submodule.Quotient.equiv C A (M 0) (hmap 0 (by simp [D]))
  let g := Submodule.Quotient.equiv C A (M 1) (hmap 1 (by simp [D]))
  let f : End F (Vec 8 F ⧸ A) := (g.symm.trans e).toLinearMap
  let I := Finset.univ \ D
  let v (j : Fin 18) := A.mkQ (d.a j)
  have hI : I.card = 16 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    change I.card + D.card = _ at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hV (j : Fin 18) (hj : j ∈ I) : v j ≠ 0 := by
    intro hz
    have hjD := (Finset.mem_sdiff.mp hj).2
    have hjA : d.a j ∈ A := (Submodule.Quotient.mk_eq_zero A).mp hz
    have hle : labelSpan (F := F) d.a (insert j D) ≤ A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      rcases Finset.mem_insert.mp hl with rfl | hlD
      · exact hjA
      · exact Submodule.subset_span ⟨l, hlD, rfl⟩
    have hfin := Submodule.finrank_mono hle
    have hcard : (insert j D).card = 3 := by rw [Finset.card_insert_of_notMem hjD, hD]
    rw [finrank_labelSpan_eq_card d.a ha6 (by omega : (insert j D).card ≤ 6), hcard] at hfin
    omega
  have heig (j : Fin 18) (hj : j ∈ I) : ∃ s : F, f (v j) = s • v j := by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (labelSpan_pair d.a 0 j ▸ hm 0 j)
    obtain ⟨c, k, hck⟩ := Submodule.mem_span_pair.mp (labelSpan_pair d.a 1 j ▸ hm 1 j)
    have h0 : A.mkQ (d.a 0) = 0 :=
      (Submodule.Quotient.mk_eq_zero A).mpr (Submodule.subset_span ⟨0, by simp [D], rfl⟩)
    have h1 : A.mkQ (d.a 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero A).mpr (Submodule.subset_span ⟨1, by simp [D], rfl⟩)
    have he' : e (C.mkQ (d.c j)) = b • v j := by
      change A.mkQ (mixedCoefficient (d.b 0) (d.c j)) = _
      rw [← hab, map_add, map_smul, map_smul, h0, smul_zero, zero_add]
    have hg' : g (C.mkQ (d.c j)) = k • v j := by
      change A.mkQ (mixedCoefficient (d.b 1) (d.c j)) = _
      rw [← hck, map_add, map_smul, map_smul, h1, smul_zero, zero_add]
    have hjD := (Finset.mem_sdiff.mp hj).2
    have hjC : C.mkQ (d.c j) ≠ 0 := by
      intro hz
      have hjC' := (Submodule.Quotient.mk_eq_zero C).mp hz
      have hle : labelSpan (F := F) d.c (insert j D) ≤ C := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, rfl⟩
        rcases Finset.mem_insert.mp hl with rfl | hlD
        · exact hjC'
        · exact Submodule.subset_span ⟨l, hlD, rfl⟩
      have hfin := Submodule.finrank_mono hle
      have hcard : (insert j D).card = 3 := by rw [Finset.card_insert_of_notMem hjD, hD]
      rw [finrank_labelSpan_eq_card d.c (fun K hK => (hS K hK).2.2)
        (by omega : (insert j D).card ≤ 6), hcard] at hfin
      omega
    have hk : k ≠ 0 := by
      intro hk
      apply hjC
      apply g.injective
      rw [map_zero, hg', hk, zero_smul]
    refine ⟨k⁻¹ * b, ?_⟩
    change e (g.symm (v j)) = _
    have hv' : v j = k⁻¹ • g (C.mkQ (d.c j)) := by
      rw [hg', smul_smul, inv_mul_cancel₀ hk, one_smul]
    conv_lhs => rw [hv', map_smul, g.symm_apply_apply, map_smul, he', smul_smul]
  have heigAll (j : Fin 18) : ∃ s : F, j ∈ I → f (v j) = s • v j := by
    by_cases hj : j ∈ I
    · obtain ⟨s, hs⟩ := heig j hj
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => False.elim (hj h)⟩
  choose μ hμ using heigAll
  have hdis (J : Finset (Fin 18)) (hJ : J ⊆ I) : Disjoint J D :=
    Finset.disjoint_left.mpr (fun j hj => (Finset.mem_sdiff.mp (hJ hj)).2)
  have hproj (J : Finset (Fin 18)) :
      (labelSpan (F := F) d.a (J ∪ D)).map A.mkQ = labelSpan (F := F) v J := by
    rw [labelSpan_union, Submodule.map_sup, show labelSpan (F := F) d.a D = A from rfl,
      Submodule.mkQ_map_self, sup_bot_eq, map_labelSpan]
  have h8 (J : Finset (Fin 18)) (hJ : J ⊆ I) (hj8 : 8 ≤ J.card) :
      5 ≤ finrank F (labelSpan (F := F) v J) := by
    have hjd : (J ∪ D).card = J.card + 2 := by rw [Finset.card_union_of_disjoint (hdis J hJ), hD]
    have hlo := seven_le_finrank_of_noTenFlat d.a (fun K hK => (hN K hK).1)
      (S := J ∪ D) (by omega)
    let U := labelSpan (F := F) d.a (J ∪ D)
    let q := A.mkQ.domRestrict U
    have hr : q.range = labelSpan (F := F) v J := by
      rw [show q = A.mkQ.domRestrict U from rfl, LinearMap.range_domRestrict, hproj J]
    have hk : q.ker.map U.subtype ≤ A := by
      rintro _ ⟨u, hu, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero A).mp (LinearMap.mem_ker.mp hu)
    have hkl := Submodule.finrank_mono hk
    rw [Submodule.finrank_map_subtype_eq] at hkl
    have hd := q.finrank_range_add_finrank_ker
    rw [hr] at hd
    change 7 ≤ finrank F U at hlo
    omega
  have h9 (J : Finset (Fin 18)) (hJ : J ⊆ I) (hj9 : 9 ≤ J.card) :
      labelSpan (F := F) v J = ⊤ := by
    have hjd : (J ∪ D).card = J.card + 2 := by rw [Finset.card_union_of_disjoint (hdis J hJ), hD]
    have ht := (eleven_spans_of_no_short d hS hShort (by omega : 11 ≤ (J ∪ D).card)).1
    rw [← hproj J, ht, Submodule.map_top, A.range_mkQ]
  have hd := A.finrank_quotient_add_finrank
  have hdim : finrank F (Vec 8 F ⧸ A) = 6 := by
    rw [hA, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  obtain ⟨s, hs⟩ := scalar_of_eigenlabels hdim f v I hI μ hV hμ h8 h9
  have hsub : (mixedCoefficient (d.b 0 - s • d.b 1)).range ≤ A := by
    rintro _ ⟨x, rfl⟩
    have h := congrArg (fun l : End F (Vec 8 F ⧸ A) => l (g (C.mkQ x))) hs
    change e (g.symm (g (C.mkQ x))) = s • g (C.mkQ x) at h
    rw [g.symm_apply_apply] at h
    change A.mkQ (mixedCoefficient (d.b 0) x) = s • A.mkQ (mixedCoefficient (d.b 1) x) at h
    apply (Submodule.Quotient.mk_eq_zero A).mp
    rw [mixedCoefficient_sub]
    change A.mkQ (mixedCoefficient (d.b 0) x - s • mixedCoefficient (d.b 1) x) = 0
    rw [map_sub, map_smul, h, sub_self]
  have hbD := finrank_labelSpan_eq_card d.b (fun J hJ => (hS J hJ).2.1)
    (S := D) (by omega)
  have hbne : d.b 0 - s • d.b 1 ≠ 0 := by
    intro h
    have hle : labelSpan (F := F) d.b D ≤ Submodule.span F {d.b 1} := by
      rw [show D = {0, 1} from rfl, labelSpan_pair]
      apply Submodule.span_le.mpr
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · rw [sub_eq_zero.mp h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.subset_span hw
    have hfin := Submodule.finrank_mono hle
    have hs1 : finrank F (Submodule.span F {d.b 1}) ≤ 1 := singleton_finrank_le _
    omega
  have hle := Submodule.finrank_mono hsub
  rcases finrank_mixedCoefficient_range _ hbne with h4 | h8 <;> omega

end SixWiseFlat
end OctonionRank
