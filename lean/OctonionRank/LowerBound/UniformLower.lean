import OctonionRank.LowerBound.RegularQuaternion
import OctonionRank.LowerBound.Pencils
import OctonionRank.Reductions.Capacity
import OctonionRank.Reductions.AlgebraicallyClosed

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_first_factors_separate {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x : Vec 8 F} (hx : x ≠ 0) :
    ∃ i, zornPolar (polarDualCoordinates (d.a i)) x ≠ 0 := by
  by_contra! h
  have hu := d.eval_eq x zornOne
  rw [eval_zornTensor, zorn_one_right] at hu
  apply hx
  funext o
  rw [congrFun hu o]
  simp [dot_polarDualCoordinates, h]

theorem zornPolar_alternating [CharP F 2] (x : Vec 8 F) : zornPolar x x = 0 := by
  have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [zornPolar_self, h, zero_mul]

/-- Four actual labels can be chosen whose common annihilator contains
a regular four-space. The family of normals needs only to separate points. -/
theorem zorn_regular_annihilator_of_four_labels [CharP F 2] {r : ℕ}
    (p : Fin r → Vec 8 F) (hSep : ∀ x ≠ 0, ∃ i, zornPolar (p i) x ≠ 0) :
    ∃ S : Finset (Fin r), S.card = 4 ∧
      ∃ W : Submodule F (Vec 8 F), finrank F W = 4 ∧ ZornPolarRegular W ∧
        ∀ i ∈ S, ∀ x ∈ W, zornPolar (p i) x = 0 := by
  classical
  have hz0 (z : Vec 8 F) : zornPolar 0 z = 0 := by simp [zornPolar]
  have hone : (zornOne : Vec 8 F) ≠ 0 := by
    intro h
    have h' := congrFun h 0
    exact one_ne_zero h'
  obtain ⟨i, hi⟩ := hSep zornOne hone
  let u := p i
  have hu0 : u ≠ 0 := by
    intro h
    change zornPolar u zornOne ≠ 0 at hi
    exact hi (h.symm ▸ hz0 zornOne)
  obtain ⟨j, hj⟩ := hSep u hu0
  let c := zornPolar u (p j)
  have hc : c ≠ 0 := by
    change zornPolar u (p j) ≠ 0
    rwa [zornPolar_symm]
  let v := c⁻¹ • p j
  have huv : zornPolar u v = 1 := by
    change zornPolar u (c⁻¹ • p j) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ hc
  let V : Submodule F (Vec 8 F) := ⊤
  have hV : ZornPolarRegular V := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  have hDimV : finrank F V = 8 := by simp [V, finrank_top, Module.finrank_fintype_fun_eq_card]
  let H := pairOrthogonal V u v
  have hH : ZornPolarRegular H := pairOrthogonal_regular_of_self hV
    Submodule.mem_top Submodule.mem_top (zornPolar_alternating _) (zornPolar_alternating _) huv
  have hDimH : finrank F H + 2 = finrank F V := pairOrthogonal_finrank_of_self V
    Submodule.mem_top Submodule.mem_top (zornPolar_alternating _) (zornPolar_alternating _) huv
  have hji (x : Vec 8 F) (hx : x ∈ H) : zornPolar (p j) x = 0 := by
    have hvx := ((mem_pairOrthogonal _ _ _ _).mp hx).2.2
    change zornPolar (c⁻¹ • p j) x = 0 at hvx
    rw [zornPolar_smul_left] at hvx
    exact (mul_eq_zero.mp hvx).resolve_left (inv_ne_zero hc)
  obtain ⟨w, hw, hwq⟩ := zorn_exists_anisotropic hH (by omega)
  have hw0 : w ≠ 0 := by
    intro h
    exact hwq (by simp [h, zornNorm])
  obtain ⟨k, hk⟩ := hSep w hw0
  let a := pairOrthogonalProjection u v (p k)
  have ha : a ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating _) (zornPolar_alternating _) huv
  have haw : zornPolar a w ≠ 0 := (pairOrthogonalProjection_polar hw).symm ▸ hk
  have ha0 : a ≠ 0 := by intro h; exact haw (h.symm ▸ hz0 w)
  obtain ⟨l, hl⟩ := hSep a ha0
  let b₀ := pairOrthogonalProjection u v (p l)
  have hb₀ : b₀ ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating _) (zornPolar_alternating _) huv
  let e := zornPolar a b₀
  have he : e ≠ 0 := by
    change zornPolar a b₀ ≠ 0
    rw [zornPolar_symm, pairOrthogonalProjection_polar ha]
    exact hl
  let b := e⁻¹ • b₀
  have hb : b ∈ H := H.smul_mem _ hb₀
  have hab : zornPolar a b = 1 := by
    change zornPolar a (e⁻¹ • b₀) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ he
  let W := pairOrthogonal H a b
  have hW := pairOrthogonal_regular_of_self hH ha hb
    (zornPolar_alternating _) (zornPolar_alternating _) hab
  have hDimW := pairOrthogonal_finrank_of_self H ha hb
    (zornPolar_alternating _) (zornPolar_alternating _) hab
  change finrank F W + 2 = finrank F H at hDimW
  have hij : i ≠ j := by
    rintro rfl
    exact hj (zornPolar_alternating _)
  have hik : i ≠ k := by
    rintro rfl
    exact hk ((mem_pairOrthogonal _ _ _ _).mp hw).2.1
  have hjk : j ≠ k := by
    rintro rfl
    exact hk (hji w hw)
  have hil : i ≠ l := by
    rintro rfl
    exact hl ((mem_pairOrthogonal _ _ _ _).mp ha).2.1
  have hjl : j ≠ l := by
    rintro rfl
    exact hl (hji a ha)
  have hkl : k ≠ l := by
    rintro rfl
    exact hl ((pairOrthogonalProjection_polar ha).symm.trans (by exact zornPolar_alternating _))
  let labels : Fin 4 → Fin r := ![i, j, k, l]
  have hInj : Function.Injective labels := by
    intro x y h
    fin_cases x <;> fin_cases y <;>
      simp [labels, hij, hik, hil, hjk, hjl, hkl, Ne.symm hij, Ne.symm hik, Ne.symm hil,
        Ne.symm hjk, Ne.symm hjl, Ne.symm hkl] at h ⊢
  refine ⟨Finset.univ.image labels, by simp [Finset.card_image_of_injective _ hInj],
    W, by omega, hW, ?_⟩
  intro z hz x hx
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hxH, hax, hbx⟩ := (mem_pairOrthogonal _ _ _ _).mp hx
  fin_cases m
  · exact ((mem_pairOrthogonal _ _ _ _).mp hxH).2.1
  · exact hji x hxH
  · exact (pairOrthogonalProjection_polar hxH).symm.trans hax
  · change zornPolar (e⁻¹ • b₀) x = 0 at hbx
    rw [zornPolar_smul_left, pairOrthogonalProjection_polar hxH] at hbx
    exact (mul_eq_zero.mp hbx).resolve_left (inv_ne_zero he)

theorem zorn_decomposition_length_ge_18_closed [CharP F 2] [IsAlgClosed F] {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) : 18 ≤ r := by
  classical
  obtain ⟨S, hcard, W, hDim, hRegular, hAnn⟩ :=
    zorn_regular_annihilator_of_four_labels (fun i => polarDualCoordinates (d.a i))
      (fun _ hx => zorn_first_factors_separate d hx)
  let B := Module.finBasisOfFinrankEq F W hDim
  let f : Vec 4 F →ₗ[F] Vec 8 F := W.subtype.comp B.equivFun.symm.toLinearMap
  let A : Matrix (Fin 8) (Fin 4) F := LinearMap.toMatrix' f
  have hMat : A.mulVecLin = f := Matrix.toLin'_toMatrix' f
  have hA : LinearMap.range A.mulVecLin = W := by
    rw [hMat]
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact (B.equivFun.symm x).2
    · intro hu
      exact ⟨B.equivFun ⟨u, hu⟩, congrArg Subtype.val (B.equivFun.symm_apply_apply ⟨u, hu⟩)⟩
  have hLower : 14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) A) := by
    apply zorn_regular_restriction_lower A
    · rwa [hA]
    · rw [hA, hDim]
  have hKilled : S ⊆ killedTerms d A := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    change dot (d.a i) (A.col j) = 0
    rw [dot_polarDualCoordinates]
    apply hAnn i hi
    rw [← hA]
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩
  have hCap := capacity_inequality d A 14 hLower
  have hLe := Finset.card_le_card hKilled
  omega

/-- Ordinary tensor rank is at least eighteen over every characteristic-two field. -/
theorem rank_ge_18_characteristicTwo [CharP F 2] :
    18 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) := by
  apply (le_tensorRank_iff _ _).2
  intro r d
  obtain ⟨e⟩ := zorn_decomposition_over_binary_closure (Nonempty.intro d)
  let : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_ringHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  exact zorn_decomposition_length_ge_18_closed e

end OctonionRank
