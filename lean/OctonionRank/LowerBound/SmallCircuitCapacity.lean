import OctonionRank.LowerBound.UniformLower
import OctonionRank.LowerBound.SubspaceSupport
import OctonionRank.LowerBound.PairedPencilContraction
import OctonionRank.LowerBound.QuarticConic
import OctonionRank.LowerBound.ThreeModeNullActivity
import OctonionRank.Reductions.MinimalConciseness

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2]

theorem zorn_regular_four_space_support_lower [IsAlgClosed F] {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 4) (hRegular : ZornPolarRegular W) :
    14 ≤ (subspaceSupport d.a W).card := by
  obtain ⟨A,hA,_⟩ := exists_basis_columns W hW
  have hLower : 14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) A) := by
    apply zorn_regular_restriction_lower A
    · rwa [hA]
    · rw [hA,hW]
  have hUpper := restriction_rank_le_subspaceSupport d A
  rw [hA] at hUpper
  exact hLower.trans hUpper

theorem zorn_regular_four_space_kills_at_most_four_labels [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 4) (hRegular : ZornPolarRegular W)
    (S : Finset (Fin 18)) (hS : ∀ i ∈ S, ∀ x ∈ W, zornPolar (polarDualCoordinates (d.a i)) x = 0) :
    S.card ≤ 4 := by
  have hDis : Disjoint S (subspaceSupport d.a W) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨x,hx,hn⟩ := (mem_subspaceSupport _ _ _).mp he
    rw [dot_polarDualCoordinates] at hn
    exact hn (hS i hi x hx)
  have hCard := Finset.card_le_univ (S ∪ subspaceSupport d.a W)
  rw [Finset.card_union_of_disjoint hDis,Fintype.card_fin] at hCard
  have h := zorn_regular_four_space_support_lower d W hW hRegular
  omega

theorem zorn_pair_orthogonal_top_regular (u v : Vec 8 F) (huv : zornPolar u v = 1) :
    let H := pairOrthogonal ⊤ u v
    finrank F H = 6 ∧ ZornPolarRegular H := by
  dsimp only
  have hTop : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y,hy⟩ := exists_polar_eq_one hx
    exact ⟨y,Submodule.mem_top,hy⟩
  have h := pairOrthogonal_finrank_of_self (⊤ : Submodule F (Vec 8 F))
    Submodule.mem_top Submodule.mem_top (zornPolar_alternating u) (zornPolar_alternating v) huv
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact ⟨by omega,pairOrthogonal_regular_of_self hTop Submodule.mem_top Submodule.mem_top
    (zornPolar_alternating u) (zornPolar_alternating v) huv⟩

theorem zorn_regular_pair_orthogonal_loses_two_more_labels {r : ℕ}
    (p : Fin r → Vec 8 F) (hSep : ∀ x ≠ 0, ∃ i, zornPolar (p i) x ≠ 0)
    (u v : Vec 8 F) (huv : zornPolar u v = 1) :
    let H := pairOrthogonal ⊤ u v
    ∃ k l : Fin r, k ≠ l ∧ (∃ w ∈ H, zornPolar (p k) w ≠ 0) ∧
      (∃ w ∈ H, zornPolar (p l) w ≠ 0) ∧
      ∃ W : Submodule F (Vec 8 F), W ≤ H ∧ finrank F W = 4 ∧ ZornPolarRegular W ∧
        (∀ w ∈ W, zornPolar (p k) w = 0 ∧ zornPolar (p l) w = 0) := by
  dsimp only
  let H := pairOrthogonal ⊤ u v
  obtain ⟨hDimH,hH⟩ := zorn_pair_orthogonal_top_regular u v huv
  change finrank F H = 6 at hDimH
  change ZornPolarRegular H at hH
  obtain ⟨w,hw,hwq⟩ := zorn_exists_anisotropic hH (by omega)
  have hw0 : w ≠ 0 := fun h => hwq (by simp [h,zornNorm])
  obtain ⟨k,hk⟩ := hSep w hw0
  let a := pairOrthogonalProjection u v (p k)
  have ha : a ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating u) (zornPolar_alternating v) huv
  have haw : zornPolar a w ≠ 0 := (pairOrthogonalProjection_polar hw).symm ▸ hk
  have ha0 : a ≠ 0 := fun h => haw (by simp [h,zornPolar])
  obtain ⟨l,hl⟩ := hSep a ha0
  let b := pairOrthogonalProjection u v (p l)
  have hb : b ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating u) (zornPolar_alternating v) huv
  let t := zornPolar a b
  have ht : t ≠ 0 := by
    change zornPolar a b ≠ 0
    rw [zornPolar_symm,pairOrthogonalProjection_polar ha]
    exact hl
  let b' := t⁻¹ • b
  have hb' : b' ∈ H := H.smul_mem _ hb
  have hab : zornPolar a b' = 1 := by
    change zornPolar a (t⁻¹ • b) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ ht
  let W := pairOrthogonal H a b'
  have hW := pairOrthogonal_regular_of_self hH ha hb'
    (zornPolar_alternating a) (zornPolar_alternating b') hab
  have hDimW := pairOrthogonal_finrank_of_self H ha hb'
    (zornPolar_alternating a) (zornPolar_alternating b') hab
  change finrank F W + 2 = finrank F H at hDimW
  have hkl : k ≠ l := by
    rintro rfl
    exact hl ((pairOrthogonalProjection_polar ha).symm.trans (zornPolar_alternating a))
  refine ⟨k,l,hkl,⟨w,hw,hk⟩,⟨a,ha,hl⟩,W,fun x hx => hx.1,by omega,hW,?_⟩
  intro x hx
  obtain ⟨hxH,hax,hbx⟩ := (mem_pairOrthogonal _ _ _ _).mp hx
  refine ⟨(pairOrthogonalProjection_polar hxH).symm.trans hax,?_⟩
  change zornPolar (t⁻¹ • b) x = 0 at hbx
  rw [zornPolar_smul_left,pairOrthogonalProjection_polar hxH] at hbx
  exact (mul_eq_zero.mp hbx).resolve_left (inv_ne_zero ht)

theorem zorn_regular_four_space_killing_polar_zero_pair_and_two_labels {r : ℕ}
    (p : Fin r → Vec 8 F) (hSep : ∀ x ≠ 0, ∃ i, zornPolar (p i) x ≠ 0)
    (u v : Vec 8 F) (hu : u ≠ 0) (hv : ∀ s : F, v ≠ s • u) (huv : zornPolar u v = 0) :
    let U := Submodule.span F ({u,v} : Set (Vec 8 F))
    ∃ k l : Fin r, k ≠ l ∧ (∃ w ∈ U, zornPolar (p k) w ≠ 0) ∧
      (∃ w ∈ U, zornPolar (p l) w ≠ 0) ∧
      ∃ W : Submodule F (Vec 8 F), finrank F W = 4 ∧ ZornPolarRegular W ∧
        (∀ t ∈ W, zornPolar (p k) t = 0 ∧ zornPolar (p l) t = 0) ∧
        (∀ w ∈ U, ∀ t ∈ W, zornPolar w t = 0) := by
  dsimp only
  let U := Submodule.span F ({u,v} : Set (Vec 8 F))
  obtain ⟨k,hk⟩ := hSep u hu
  let s := zornPolar u (p k)
  have hs : s ≠ 0 := by rw [show s = zornPolar (p k) u from zornPolar_symm u (p k)]; exact hk
  let w := s⁻¹ • p k
  have huw : zornPolar u w = 1 := by
    change zornPolar u (s⁻¹ • p k) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ hs
  let H := pairOrthogonal ⊤ u w
  obtain ⟨hHDim,hH⟩ := zorn_pair_orthogonal_top_regular u w huw
  change finrank F H = 6 at hHDim
  let a := pairOrthogonalProjection u w v
  have ha : a ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating u) (zornPolar_alternating w) huw
  have he : a = v - (zornPolar w v) • u := by
    simp [a,pairOrthogonalProjection,huv,sub_eq_add_neg,neg_smul]
  have hvA : v = a + zornPolar w v • u := by rw [he,sub_add_cancel]
  have haN : a ≠ 0 := fun h => hv (zornPolar w v) (hvA.trans (by rw [h,zero_add]))
  obtain ⟨l,hl⟩ := hSep a haN
  let b := pairOrthogonalProjection u w (p l)
  have hb : b ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating u) (zornPolar_alternating w) huw
  let t := zornPolar a b
  have ht : t ≠ 0 := by
    change zornPolar a b ≠ 0
    rw [zornPolar_symm,pairOrthogonalProjection_polar ha]
    exact hl
  let b' := t⁻¹ • b
  have hb' : b' ∈ H := H.smul_mem _ hb
  have hab' : zornPolar a b' = 1 := by
    change zornPolar a (t⁻¹ • b) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ ht
  let W := pairOrthogonal H a b'
  have hW := pairOrthogonal_regular_of_self hH ha hb' (zornPolar_alternating a) (zornPolar_alternating b') hab'
  have hDim := pairOrthogonal_finrank_of_self H ha hb' (zornPolar_alternating a) (zornPolar_alternating b') hab'
  change finrank F W + 2 = finrank F H at hDim
  have hkH (x : Vec 8 F) (hx : x ∈ H) : zornPolar (p k) x = 0 := by
    have h := hx.2.2
    change zornPolar (s⁻¹ • p k) x = 0 at h
    rw [zornPolar_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hs)
  have huU : u ∈ U := Submodule.subset_span (Set.mem_insert _ _)
  have hvU : v ∈ U := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have haU : a ∈ U := he.symm ▸ U.sub_mem hvU (U.smul_mem _ huU)
  refine ⟨k,l,fun he => hl (he ▸ hkH a ha),⟨u,huU,hk⟩,⟨a,haU,hl⟩,W,by omega,hW,?_,?_⟩
  · intro x hx
    refine ⟨hkH x hx.1,?_⟩
    have he := hx.2.2
    change zornPolar (t⁻¹ • b) x = 0 at he
    rw [zornPolar_smul_left,pairOrthogonalProjection_polar hx.1] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero ht)
  · intro y hy x hx
    have hU : U ≤ (zornPolarForm x).ker := by
      apply Submodule.span_le.mpr
      intro z hz
      rcases hz with hz | hz
      · change zornPolar x z = 0
        rw [show z = u from hz]
        rw [zornPolar_symm]
        exact hx.1.2.1
      · change zornPolar x z = 0
        have hax : zornPolar a x = 0 := hx.2.1
        have hux : zornPolar u x = 0 := hx.1.2.1
        rw [Set.mem_singleton_iff.mp hz,zornPolar_symm,hvA,zornPolar_add_left,zornPolar_smul_left,hax,hux,mul_zero,add_zero]
    rw [zornPolar_symm]
    exact hU hy

variable [IsAlgClosed F]

private theorem regular_four_capacity_of_added_labels
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 4) (hReg : ZornPolarRegular W)
    (hKill : ∀ i ∈ S, ∀ x ∈ W, zornPolar (polarDualCoordinates (d.a i)) x = 0)
    (k l : Fin 18) (hkl : k ≠ l) (hk : k ∉ S) (hl : l ∉ S)
    (hExtra : ∀ w ∈ W, zornPolar (polarDualCoordinates (d.a k)) w = 0 ∧
      zornPolar (polarDualCoordinates (d.a l)) w = 0) :
    S.card + 2 ≤ 4 := by
  have h := zorn_regular_four_space_kills_at_most_four_labels d W hW hReg (S ∪ {k,l})
    (fun j hj w hw => by
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hKill j hj w hw
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hExtra w hw).1
        · obtain rfl := Finset.mem_singleton.mp hj
          exact (hExtra w hw).2)
  have hd : Disjoint S ({k,l} : Finset (Fin 18)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hk hi
    · obtain rfl := Finset.mem_singleton.mp hj
      exact hl hi
  rwa [Finset.card_union_of_disjoint hd,Finset.card_pair hkl] at h

set_option maxHeartbeats 900000 in
theorem zorn_first_labels_through_three_independent
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) (hS : S.card ≤ 3) :
    LinearIndependent F (fun i : S => d.a i.1) := by
  classical
  let pd := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  let p (j : Fin 18) := pd (d.a j)
  let C := labelSpan (F := F) p S
  have hSep : ∀ x ≠ 0, ∃ i, zornPolar (p i) x ≠ 0 := fun _ hx => zorn_first_factors_separate d hx
  have hPC (i : Fin 18) (hi : i ∈ S) : p i ∈ C := Submodule.subset_span ⟨i,hi,rfl⟩
  have hNZ (i : Fin 18) : p i ≠ 0 := by
    intro h
    have hA : d.a i = 0 := pd.injective (h.trans pd.map_zero.symm)
    have hRank := tensorRank_lt_of_zero_term d i (fun k l o => by simp [hA])
    have hMin : 18 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) := rank_ge_18_characteristicTwo
    omega
  have hDim : finrank F C ≤ S.card := by
    have hImage : C = Submodule.span F (Set.range (fun i : S => p i.1)) := by
      unfold C labelSpan
      congr 1
      ext x
      exact ⟨fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩,fun ⟨i,he⟩ => ⟨i.1,i.2,he⟩⟩
    rw [hImage]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_coe S)
  by_contra h
  have hSmall : finrank F C < S.card := by
    have he : finrank F C = finrank F (labelSpan (F := F) d.a S) :=
      finrank_labelSpan_unchanged_of_injective d.a S pd.toLinearMap pd.injective
    exact lt_of_le_of_ne hDim (fun he' => h ((linearIndependent_labelSpan_card d.a S).mpr (he'.symm.trans he)))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hPositive : 0 < finrank F C :=
    (Module.finrank_pos_iff_exists_ne_zero (R := F)).mpr ⟨⟨p i,hPC i hi⟩,fun he => hNZ i (congrArg Subtype.val he)⟩
  have hExtend (S' : Finset (Fin 18)) (hS' : 3 ≤ S'.card) (u v : Vec 8 F) (huv : zornPolar u v = 1)
      (hAnn : ∀ i ∈ S', ∀ w ∈ pairOrthogonal ⊤ u v, zornPolar (p i) w = 0) : False := by
    obtain ⟨k,l,hkl,⟨a,ha,haNZ⟩,⟨b,hb,hbNZ⟩,W,hWH,hW,hReg,hExtra⟩ :=
      zorn_regular_pair_orthogonal_loses_two_more_labels p hSep u v huv
    have hCap := regular_four_capacity_of_added_labels d S' W hW hReg
      (fun j hj w hw => hAnn j hj w (hWH hw)) k l hkl
      (fun h => haNZ (hAnn k h a ha)) (fun h => hbNZ (hAnn l h b hb)) hExtra
    omega
  by_cases hOne : finrank F C = 1
  · let u := p i
    have hUC : Submodule.span F {u} = C := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hPC i hi))
      · rw [hOne,finrank_span_singleton (hNZ i)]
    obtain ⟨j,hj⟩ := hSep u (hNZ i)
    have hjS : j ∉ S := by
      intro h
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hUC.symm ▸ hPC j h)
      exact hj (by rw [← ha,zornPolar_smul_left,zornPolar_alternating,mul_zero])
    let t := zornPolar u (p j)
    have ht : t ≠ 0 := by
      change zornPolar u (p j) ≠ 0
      rwa [zornPolar_symm]
    let v := t⁻¹ • p j
    have huv : zornPolar u v = 1 := by
      change zornPolar u (t⁻¹ • p j) = 1
      rw [zornPolar_smul_right]
      exact inv_mul_cancel₀ ht
    apply hExtend (insert j S) (by rw [Finset.card_insert_of_notMem hjS]; omega) u v huv
    intro k hk x hx
    rcases Finset.mem_insert.mp hk with hk | hk
    · subst k
      have he := hx.2.2
      change zornPolar (t⁻¹ • p j) x = 0 at he
      rw [zornPolar_smul_left] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero ht)
    · obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hUC.symm ▸ hPC k hk)
      have he : zornPolar u x = 0 := hx.2.1
      rw [← ha,zornPolar_smul_left,he,mul_zero]
  · have hTwo : finrank F C = 2 := by omega
    obtain ⟨u,hu,v,hv,huN,hvSep⟩ := zorn_plane_has_independent_vectors C hTwo
    let U := Submodule.span F ({u,v} : Set (Vec 8 F))
    have hUC : U = C := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_le.mpr
        rintro w (rfl | h)
        · exact hu
        · obtain rfl := Set.mem_singleton_iff.mp h
          exact hv
      · rw [hTwo]
        have hLI : LinearIndependent F (![v,u] : Fin 2 → Vec 8 F) := by
          rw [linearIndependent_fin2]
          exact ⟨huN,fun s he => hvSep s he.symm⟩
        have hRange : Set.range (![v,u] : Fin 2 → Vec 8 F) = {u,v} := by ext w; simp
        change 2 ≤ finrank F (Submodule.span F ({u,v} : Set (Vec 8 F)))
        rw [← hRange,finrank_span_eq_card hLI,Fintype.card_fin]
    by_cases huv : zornPolar u v = 0
    · obtain ⟨k,l,hkl,⟨a,ha,haNZ⟩,⟨b,hb,hbNZ⟩,W,hW,hReg,hExtra,hAnn⟩ :=
        zorn_regular_four_space_killing_polar_zero_pair_and_two_labels p hSep u v huN hvSep huv
      have hOrth (x y : Vec 8 F) (hx : x ∈ U) (hy : y ∈ U) : zornPolar x y = 0 := by
        have hBase (z : Vec 8 F) (hz : z ∈ ({u,v} : Set (Vec 8 F))) :
            U ≤ (zornPolarForm z).ker := by
          apply Submodule.span_le.mpr
          intro w hw
          change zornPolar z w = 0
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz hw
          rcases hz with hz | hz <;> rcases hw with hw | hw <;>
            rw [hz,hw]
          · exact zornPolar_alternating _
          · exact huv
          · exact (zornPolar_symm v u).trans huv
          · exact zornPolar_alternating _
        have h : U ≤ (zornPolarForm y).ker := Submodule.span_le.mpr (fun z hz => by
          change zornPolar y z = 0
          rw [zornPolar_symm]
          exact hBase z hz hy)
        exact (zornPolar_symm x y).trans (h hx)
      have hCap := regular_four_capacity_of_added_labels d S W hW hReg
        (fun j hj w hw => hAnn (p j) (show p j ∈ U from hUC.symm ▸ hPC j hj) w hw) k l hkl
        (fun he => haNZ (hOrth (p k) a (hUC.symm ▸ hPC k he) ha))
        (fun he => hbNZ (hOrth (p l) b (hUC.symm ▸ hPC l he) hb)) hExtra
      omega
    · let t := zornPolar u v
      let v' := t⁻¹ • v
      have huv' : zornPolar u v' = 1 := by
        change zornPolar u (t⁻¹ • v) = 1
        rw [zornPolar_smul_right]
        exact inv_mul_cancel₀ huv
      apply hExtend S (by omega) u v' huv'
      intro j hj x hx
      have hU : U ≤ (zornPolarForm x).ker := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases hz with hz | hz
        · change zornPolar x z = 0
          rw [show z = u from hz,zornPolar_symm]
          exact hx.2.1
        · change zornPolar x z = 0
          rw [Set.mem_singleton_iff.mp hz,zornPolar_symm]
          have hz := hx.2.2
          change zornPolar (t⁻¹ • v) x = 0 at hz
          rw [zornPolar_smul_left] at hz
          exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero huv)
      exact (zornPolar_symm (p j) x).trans (hU (hUC.symm ▸ hPC j hj))

theorem zorn_four_label_rank_three_normals_polar_zero
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3) :
    let U := labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S
    ∀ x ∈ U, ∀ y ∈ U, zornPolar x y = 0 := by
  dsimp only
  let p (i : Fin 18) := polarDualCoordinates (d.a i)
  let U := labelSpan (F := F) p S
  have hU : finrank F U = 3 := (finrank_labelSpan_unchanged_of_injective d.a S polarDualCoordinatesLinear
    (Function.LeftInverse.injective polarDualCoordinates_involutive)).trans hRank
  intro x hx y hy
  by_contra hxy
  let v := (zornPolar x y)⁻¹ • y
  have hv : v ∈ U := U.smul_mem _ hy
  have hxv : zornPolar x v = 1 := by
    change zornPolar x ((zornPolar x y)⁻¹ • y) = 1
    rw [zornPolar_smul_right,inv_mul_cancel₀ hxy]
  let R := pairOrthogonal U x v
  let H := pairOrthogonal ⊤ x v
  obtain ⟨hHDim,hH⟩ := zorn_pair_orthogonal_top_regular x v hxv
  change finrank F H = 6 at hHDim
  have hR := pairOrthogonal_finrank_of_self U hx hv (zornPolar_alternating x) (zornPolar_alternating v) hxv
  change finrank F R + 2 = finrank F U at hR
  obtain ⟨r,hr⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := R)).mp (by omega)
  let a : Vec 8 F := r.1
  have haR : a ∈ R := r.2
  have haH : a ∈ H := ⟨Submodule.mem_top,haR.2⟩
  have haN : a ≠ 0 := fun h => hr (Subtype.ext h)
  have hSpan : Submodule.span F {a} = R := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haR)
    · rw [finrank_span_singleton haN]
      omega
  obtain ⟨j,hj⟩ := zorn_first_factors_separate d haN
  change zornPolar (p j) a ≠ 0 at hj
  have hProj (u : Vec 8 F) (hu : u ∈ U) :
      ∃ s : F, s • a = pairOrthogonalProjection x v u := by
    have h := pairOrthogonalProjection_mem hx hv hu (zornPolar_alternating x) (zornPolar_alternating v) hxv
    change pairOrthogonalProjection x v u ∈ R at h
    rw [← hSpan] at h
    exact Submodule.mem_span_singleton.mp h
  have hjS : j ∉ S := by
    intro hjS
    obtain ⟨s,hs⟩ := hProj (p j) (Submodule.subset_span ⟨j,hjS,rfl⟩)
    apply hj
    rw [← pairOrthogonalProjection_polar haH,← hs,zornPolar_smul_left,zornPolar_alternating,mul_zero]
  let b := pairOrthogonalProjection x v (p j)
  have hb : b ∈ H := pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top
    Submodule.mem_top (zornPolar_alternating x) (zornPolar_alternating v) hxv
  let t := zornPolar a b
  have ht : t ≠ 0 := by
    change zornPolar a b ≠ 0
    rw [zornPolar_symm,pairOrthogonalProjection_polar haH]
    exact hj
  let b' := t⁻¹ • b
  have hb' : b' ∈ H := H.smul_mem _ hb
  have hab' : zornPolar a b' = 1 := by
    change zornPolar a (t⁻¹ • b) = 1
    rw [zornPolar_smul_right]
    exact inv_mul_cancel₀ ht
  let W := pairOrthogonal H a b'
  have hW := pairOrthogonal_regular_of_self hH haH hb' (zornPolar_alternating a) (zornPolar_alternating b') hab'
  have hD := pairOrthogonal_finrank_of_self H haH hb' (zornPolar_alternating a) (zornPolar_alternating b') hab'
  change finrank F W + 2 = finrank F H at hD
  have hKill (i : Fin 18) (hi : i ∈ insert j S) (w : Vec 8 F) (hw : w ∈ W) : zornPolar (p i) w = 0 := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h := hw.2.2
      change zornPolar (t⁻¹ • b) w = 0 at h
      rw [zornPolar_smul_left,pairOrthogonalProjection_polar hw.1] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ht)
    · obtain ⟨s,hs⟩ := hProj (p i) (Submodule.subset_span ⟨i,hi,rfl⟩)
      have he : zornPolar a w = 0 := hw.2.1
      rw [← pairOrthogonalProjection_polar hw.1,← hs,zornPolar_smul_left,he,mul_zero]
  have hContra := zorn_regular_four_space_kills_at_most_four_labels d W (by omega) hW (insert j S) hKill
  rw [Finset.card_insert_of_notMem hjS,hS] at hContra
  omega

theorem zorn_all_modes_labels_through_three_independent
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) (hS : S.card ≤ 3) :
    LinearIndependent F (fun i : S => d.a i.1) ∧
    LinearIndependent F (fun i : S => d.b i.1) ∧ LinearIndependent F (fun i : S => d.c i.1) := by
  let e := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let g := e.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have he := zorn_first_labels_through_three_independent e S hS
  have hg := zorn_first_labels_through_three_independent g S hS
  have hgEq : g.a = d.b := by
    funext i
    change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
    rw [zornConjugate_involutive,polarDualCoordinates_involutive]
  rw [hgEq] at hg
  have hRank : finrank F (labelSpan (F := F) e.a S) = finrank F (labelSpan (F := F) d.c S) :=
    finrank_labelSpan_unchanged_of_injective d.c S zornOutputCycleInputEquiv.symm.toLinearMap
      zornOutputCycleInputEquiv.symm.injective
  exact ⟨zorn_first_labels_through_three_independent d S hS,hg,
    (linearIndependent_labelSpan_card d.c S).mpr (((linearIndependent_labelSpan_card e.a S).mp he).trans hRank)⟩

end OctonionRank
