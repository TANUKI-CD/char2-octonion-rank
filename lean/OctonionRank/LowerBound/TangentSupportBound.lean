import OctonionRank.LowerBound.ActiveTangentFactors
import OctonionRank.LowerBound.GaleOverlap

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2]

/-- A tangent three-space supported on thirteen labels is impossible when
the active slice has opposing ranks seven and eight and one inactive
output belongs to the image of the anchor. -/
theorem tangent_support_bound_with_one_kernel
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (R : Finset (Fin 18)) (hR : R.card = 5) {x y z : Vec 8 F}
    (hx : x ≠ 0) (hxN : zornNorm x = 0)
    (hxR : x ∈ labelKernel d.a R) (hyR : y ∈ labelKernel d.a R)
    (hzR : z ∈ labelKernel d.a R)
    (hxy : zornPolar x y = 0) (hxz : zornPolar x z = 0) (hyz : zornPolar y z = 1)
    (hB : finrank F (labelSpan (F := F) d.b (activeLabels d x)) = 7)
    (hC : labelSpan (F := F) d.c (activeLabels d x) = ⊤)
    (t : Fin 18) (htR : t ∉ R) (htI : t ∉ activeLabels d x)
    (ht : zorn (zornConjugate x) (d.c t) = 0) : False := by
  classical
  let I := activeLabels d x
  let J := Iᶜ \ R
  let B := tangentLabelInput d x I
  let C := tangentLabelOutput d I
  let V := (zornLeft x).ker
  let Q := zornLeft (zornConjugate x)
  let G := labelSpan (F := F) d.c J
  let E := G.map Q
  let q := E.mkQ.comp Q
  let W := V ⊓ labelKernel d.b J
  have htJ : t ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htI, htR⟩
  have hRsub : R ⊆ Iᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr
      (fun h => (mem_activeLabels d x i).mp h ((mem_labelKernel _ _ _).mp hxR i hi))
  have hcard : J.card + I.card = 13 := by
    rw [show J = Iᶜ \ R from rfl, Finset.card_sdiff_of_subset hRsub, Finset.card_compl,
      Fintype.card_fin, hR]
    have := Finset.card_le_univ I
    simp only [Fintype.card_fin] at this
    have := Finset.card_le_card hRsub
    rw [Finset.card_compl, Fintype.card_fin, hR] at this
    omega
  have hdim : finrank F (Vec 8 F) = 8 := by simp [Module.finrank_fintype_fun_eq_card]
  have hV : finrank F V = 4 := null_left_kernel_finrank hx hxN
  have hBker : B.ker = labelKernel d.b I :=
    tangentLabelInput_ker d x I (fun i hi => (mem_activeLabels d x i).mp hi)
  have hBk : finrank F B.ker = 1 := by
    rw [hBker]
    have hd := labelKernel_finrank d.b I
    change finrank F (labelSpan (F := F) d.b I) = 7 at hB
    omega
  have hCr : C.range = ⊤ := by
    change (tangentLabelOutput d I).range = ⊤
    rwa [tangentLabelOutput_range]
  have hCk := C.finrank_range_add_finrank_ker
  rw [hCr, finrank_top, hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hCk
  have hAnchor (v : Vec 8 F) : C (B v) = zorn x v :=
    tangentLabel_anchor d I (fun i hi => by simpa [I, mem_activeLabels] using hi) v
  have hBV : V.map B ≤ C.ker := by
    rintro _ ⟨v, hv, rfl⟩
    change C (B v) = 0
    rw [hAnchor]
    exact hv
  have hBVdim : finrank F (V.map B) = 3 := by
    let f := B.domRestrict V
    have hfr : f.range = V.map B := LinearMap.range_domRestrict _ _
    have hfk : f.ker.map V.subtype = B.ker := by
      apply le_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact LinearMap.mem_ker.mp hv
      · intro v hv
        have hvV : v ∈ V := by
          change zorn x v = 0
          rw [← hAnchor, LinearMap.mem_ker.mp hv, map_zero]
        exact ⟨⟨v, hvV⟩, hv, rfl⟩
    have hfd := f.finrank_range_add_finrank_ker
    rw [hfr, hV] at hfd
    rw [← Submodule.finrank_map_subtype_eq V f.ker, hfk, hBk] at hfd
    omega
  have hE : finrank F E + 1 ≤ J.card := by
    have hspan : E = labelSpan (F := F) (fun i => Q (d.c i)) (J.erase t) := by
      rw [show E = G.map Q from rfl, show G = labelSpan (F := F) d.c J from rfl,
        map_labelSpan]
      conv_lhs => rw [← Finset.insert_erase htJ, labelSpan_insert]
      change labelSpan (F := F) (fun i => Q (d.c i)) (J.erase t) ⊔
        Submodule.span F {Q (d.c t)} = _
      rw [show Q (d.c t) = 0 from ht, Submodule.span_zero_singleton, sup_bot_eq]
    have h := finrank_labelSpan_le_card (fun i => Q (d.c i)) (J.erase t)
    rw [← hspan, Finset.card_erase_of_mem htJ] at h
    have hpos : 0 < J.card := Finset.card_pos.mpr ⟨_, htJ⟩
    omega
  have hW : 4 ≤ finrank F W + J.card := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (labelKernel d.b J)
    have hk := labelKernel_finrank d.b J
    have hl := finrank_labelSpan_le_card (F := F) d.b J
    have hh := Submodule.finrank_le (V ⊔ labelKernel d.b J)
    change _ + finrank F W = _ at h
    rw [hV] at h
    omega
  let f := E.mkQ.domRestrict W
  have hf : f.range = W.map E.mkQ := LinearMap.range_domRestrict _ _
  have hfk : f.ker.map W.subtype ≤ E := by
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero E).mp (LinearMap.mem_ker.mp hv)
  have hpdim := f.finrank_range_add_finrank_ker
  have hkdim := Submodule.finrank_mono hfk
  rw [Submodule.finrank_map_subtype_eq] at hkdim
  rw [hf] at hpdim
  have hx' : zornConjugate x ≠ 0 := by
    intro he
    apply hx
    rw [← zornConjugate_involutive x, he]
    simp [zornConjugate]
  have hRange : Q.ker ≤ (zornLeft x).range := by
    have h := zornLeft_ker_eq_range_conjugate hx' (by rwa [zornNorm_conjugate])
    simpa only [zornConjugate_involutive] using h.le
  let w : I → Fˣ := fun k => Units.mk0 _ ((mem_activeLabels d x k).mp k.2)
  let X := tangentLabelLift d I w y
  let Y := tangentLabelLift d I w z
  have hErr (a : Vec 8 F) (ha : a ∈ labelKernel d.a R) (v : Vec 8 F) :
      zorn a v - C (tangentLabelLift d I w a (B v)) =
        ∑ j ∈ J, (dot (d.a j) a * dot (d.b j) v) • d.c j := by
    rw [show C = tangentLabelOutput d I from rfl, show B = tangentLabelInput d x I from rfl,
      tangentLabel_error d I w (fun _ => rfl)]
    symm
    apply Finset.sum_subset (Finset.sdiff_subset : J ⊆ Iᶜ)
    intro j hj hj'
    have hjR : j ∈ R := by
      by_contra h
      exact hj' (Finset.mem_sdiff.mpr ⟨hj, h⟩)
    rw [(mem_labelKernel _ _ _).mp ha j hjR, zero_mul, zero_smul]
  have hErrG (a : Vec 8 F) (ha : a ∈ labelKernel d.a R) (v : Vec 8 F) :
      zorn a v - C (tangentLabelLift d I w a (B v)) ∈ G := by
    rw [hErr a ha v]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hErr0 (a : Vec 8 F) (ha : a ∈ labelKernel d.a R) (v : Vec 8 F) (hv : v ∈ W) :
      C (tangentLabelLift d I w a (B v)) = zorn a v := by
    symm
    apply sub_eq_zero.mp
    rw [hErr a ha v]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(mem_labelKernel _ _ _).mp hv.2 j hj, mul_zero, zero_smul]
  have hProj (a : Vec 8 F) (ha : a ∈ labelKernel d.a R) (hxa : zornPolar x a = 0)
      (v : Vec 8 F) (hv : v ∈ V) : q (C (tangentLabelLift d I w a (B v))) = 0 := by
    have hv0 : zorn x v = 0 := hv
    have hp := zorn_polarized_composition x a v
    rw [hxa, zero_smul, hv0, zorn_zero_right, add_zero] at hp
    have h := hErrG a ha v
    have hqm : q (zorn a v - C (tangentLabelLift d I w a (B v))) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero E).mpr ⟨_, h, rfl⟩
    have hq0 : q (zorn a v) = 0 := by
      change E.mkQ (zorn (zornConjugate x) (zorn a v)) = 0
      rw [hp, map_zero]
    rw [map_sub, hq0, zero_sub, neg_eq_zero] at hqm
    exact hqm
  have hWQ : W.map E.mkQ ≤ C.ker.map (q.comp (C.comp X)) ⊔
      C.ker.map (q.comp (C.comp Y)) := by
    rintro _ ⟨v, hv, rfl⟩
    have h := zorn_tangent_lift_recover B C X Y G hRange hxy hxz hyz
      (tangentLabelLift_commute d I w y z) hAnchor (hErrG y hyR) (hErrG z hzR)
      hv.1 (hErr0 y hyR v hv) (hErr0 z hzR v hv)
    have hh : E.mkQ v ∈
        ((((C.ker.map (C.comp X)) ⊔ C.ker.map (C.comp Y)) ⊔ G).map Q).map E.mkQ :=
      ⟨v, h, rfl⟩
    have hm (D : (I → F) →ₗ[F] (I → F)) :
        ((C.ker.map (C.comp D)).map Q).map E.mkQ = C.ker.map (q.comp (C.comp D)) := by
      rw [← Submodule.map_comp Q E.mkQ, ← Submodule.map_comp]
    simp only [Submodule.map_sup] at hh
    rw [hm, hm, show G.map Q = E from rfl, Submodule.mkQ_map_self, sup_bot_eq] at hh
    exact hh
  have hub := tangent_commuting_finrank B C X Y q V (W.map E.mkQ) hBV
    (hProj y hyR hxy) (hProj z hzR hxz) hWQ
  rw [hBVdim] at hub
  omega

end SixWiseFlat
end OctonionRank
