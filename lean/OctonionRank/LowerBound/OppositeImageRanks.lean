import OctonionRank.LowerBound.EightLabelSlices

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zornRight_four_at_null {y : Vec 8 F} (hy : y ≠ 0) (hyN : zornNorm y = 0) :
    finrank F (zornRight y).range = 4 := by
  let C := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  have hRange : (zornRight y).range.map C.toLinearMap = (zornLeft (zornConjugate y)).range := by
    apply le_antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨zornConjugate t,(zorn_conjugate_product t y).symm⟩
    · rintro _ ⟨t,rfl⟩
      refine ⟨zorn (zornConjugate t) y,⟨zornConjugate t,rfl⟩,?_⟩
      change zornConjugate (zorn (zornConjugate t) y) = zorn (zornConjugate y) t
      rw [zorn_conjugate_product,zornConjugate_involutive]
  rw [← C.finrank_map_eq (zornRight y).range,hRange]
  exact zornLeft_four_at_null (zornConjugate_ne_zero hy) ((zornNorm_conjugate y).trans hyN)

private theorem zorn_e0_joint_image_rank_le_one (y : Vec 8 F) (hy0 : zornNorm y = 0)
    (hProduct : zorn (Pi.single 0 1 : Vec 8 F) y ≠ 0) :
    finrank F (((zornLeft (Pi.single 0 1 : Vec 8 F)).range ⊓ (zornRight y).range) : Submodule F (Vec 8 F)) ≤ 1 := by
  classical
  let e : Vec 8 F := Pi.single 0 1
  let W := (zornLeft e).range ⊓ (zornRight y).range
  have hRank (i : Fin 8) (h : ∀ w ∈ W, w i = 0 → w = 0) : finrank F W ≤ 1 := by
    let φ := (LinearMap.proj i : Vec 8 F →ₗ[F] F).domRestrict W
    have hInj : Function.Injective φ := LinearMap.ker_eq_bot.mp (le_antisymm (fun w hw => by
      have he : (w : Vec 8 F) = 0 := h w.1 w.2 hw
      exact (Submodule.mem_bot F).mpr (Subtype.ext he)) bot_le)
    rw [← LinearMap.finrank_range_of_inj hInj]
    simpa using (Submodule.finrank_le φ.range)
  have hData (w : Vec 8 F) (hw : w ∈ W) :
      w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 ∧ zorn w (zornConjugate y) = 0 := by
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hw
    change zorn e s = w at hs
    change zorn t y = w at ht
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [e,zorn] using (congrFun hs (4 : Fin 8)).symm
    · simpa [e,zorn] using (congrFun hs (5 : Fin 8)).symm
    · simpa [e,zorn] using (congrFun hs (6 : Fin 8)).symm
    · simpa [e,zorn] using (congrFun hs (7 : Fin 8)).symm
    · rw [← ht,zornRight_conjugate_mul,hy0,zero_smul]
  have hTop : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 ∨ y 3 ≠ 0 := by
    by_contra! h
    apply hProduct
    funext i
    fin_cases i <;> simp [zorn,h.1,h.2.1,h.2.2.1,h.2.2.2]
  by_cases hY0 : y 0 ≠ 0
  · apply hRank 0
    intro w hw hw0
    obtain ⟨hw4,hw5,hw6,hw7,hProd⟩ := hData w hw
    have h₁ : w 1 = 0 := by simpa [zorn,zornConjugate,hw0,hw4,hw5,hw6,hw7,hY0] using congrFun hProd (1 : Fin 8)
    have h₂ : w 2 = 0 := by simpa [zorn,zornConjugate,hw0,hw4,hw5,hw6,hw7,hY0] using congrFun hProd (2 : Fin 8)
    have h₃ : w 3 = 0 := by simpa [zorn,zornConjugate,hw0,hw4,hw5,hw6,hw7,hY0] using congrFun hProd (3 : Fin 8)
    funext i
    fin_cases i <;> assumption
  have hY0' : y 0 = 0 := not_not.mp hY0
  rcases hTop.resolve_left hY0 with hy | hy | hy
  · apply hRank 1
    intro w hw hw1
    obtain ⟨hw4,hw5,hw6,hw7,hProd⟩ := hData w hw
    have h₀ : w 0 = 0 := by simpa [zorn,zornConjugate,hw1,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (1 : Fin 8)
    have h₂ : w 2 = 0 := by simpa [zorn,zornConjugate,hw1,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (6 : Fin 8)
    have h₃ : w 3 = 0 := by simpa [zorn,zornConjugate,hw1,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (5 : Fin 8)
    funext i
    fin_cases i <;> assumption
  · apply hRank 2
    intro w hw hw2
    obtain ⟨hw4,hw5,hw6,hw7,hProd⟩ := hData w hw
    have h₀ : w 0 = 0 := by simpa [zorn,zornConjugate,hw2,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (2 : Fin 8)
    have h₁ : w 1 = 0 := by simpa [zorn,zornConjugate,hw2,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (6 : Fin 8)
    have h₃ : w 3 = 0 := by simpa [zorn,zornConjugate,hw2,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (4 : Fin 8)
    funext i
    fin_cases i <;> assumption
  · apply hRank 3
    intro w hw hw3
    obtain ⟨hw4,hw5,hw6,hw7,hProd⟩ := hData w hw
    have h₀ : w 0 = 0 := by simpa [zorn,zornConjugate,hw3,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (3 : Fin 8)
    have h₁ : w 1 = 0 := by simpa [zorn,zornConjugate,hw3,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (5 : Fin 8)
    have h₂ : w 2 = 0 := by simpa [zorn,zornConjugate,hw3,hw4,hw5,hw6,hw7,hY0',hy] using congrFun hProd (4 : Fin 8)
    funext i
    fin_cases i <;> assumption

theorem zorn_opposite_images_in_six_space_force_zero_product
    (x y : Vec 8 F) (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : zornNorm x = 0) (hy0 : zornNorm y = 0)
    (V : Submodule F (Vec 8 F)) (hV : finrank F V ≤ 6)
    (hLeft : ∀ z, zorn x z ∈ V) (hRight : ∀ z, zorn z y ∈ V) : zorn x y = 0 := by
  classical
  let e : Vec 8 F := Pi.single 0 1
  have he : e ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [e] at hh
  have he0 : zornNorm e = 0 := by simp [e,zornNorm]
  obtain ⟨g,hg⟩ := zorn_autotopy_maps_null he hx he0 hx0
  let v := g.second.symm y
  have hv : g.second v = y := g.second.apply_symm_apply y
  let U := V.comap g.output.toLinearMap
  have hMap : U.map g.output.toLinearMap = V := by
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hw
      refine ⟨g.output.symm w,?_,g.output.apply_symm_apply w⟩
      change g.output (g.output.symm w) ∈ V
      simpa only [LinearEquiv.apply_symm_apply] using hw
  have hU := g.output.finrank_map_eq U
  rw [hMap] at hU
  have hLeft' : (zornLeft e).range ≤ U := by
    rintro _ ⟨t,rfl⟩
    change g.output (zorn e t) ∈ V
    rw [← g.law,hg]
    exact hLeft _
  have hRight' : (zornRight v).range ≤ U := by
    rintro _ ⟨t,rfl⟩
    change g.output (zorn t v) ∈ V
    rw [← g.law,hv]
    exact hRight _
  have hRv : (zornRight v).range.map g.output.toLinearMap = (zornRight y).range := by
    ext w
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨g.first t,?_⟩
      change zorn (g.first t) y = g.output (zorn t v)
      rw [← hv,g.law]
    · rintro ⟨t,rfl⟩
      refine ⟨zorn (g.first.symm t) v,⟨g.first.symm t,rfl⟩,?_⟩
      change g.output (zorn (g.first.symm t) v) = zorn t y
      rw [← g.law,g.first.apply_symm_apply,hv]
  have hRightDim := g.output.finrank_map_eq (zornRight v).range
  rw [hRv,zornRight_four_at_null hy hy0] at hRightDim
  have hv0 : zornNorm v = 0 := by
    by_contra h
    have hTop : (zornRight v).range = ⊤ := LinearMap.range_eq_top.mpr (zornRightEquiv v h).surjective
    rw [hTop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hRightDim
    omega
  have heV : zorn e v = 0 := by
    by_contra h
    have hMeet := zorn_e0_joint_image_rank_le_one v hv0 h
    have hJoin := Submodule.finrank_mono (sup_le hLeft' hRight')
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq (zornLeft e).range (zornRight v).range
    rw [zornLeft_four_at_null he he0,← hRightDim] at hDim
    change finrank F (((zornLeft e).range ⊓ (zornRight v).range) : Submodule F (Vec 8 F)) ≤ 1 at hMeet
    omega
  rw [← hg,← hv,g.law,heV,map_zero]

end OctonionRank
