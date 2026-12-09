import OctonionRank.LowerBound.PrimitiveCopyObstruction

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def spinLowerLeft (D : (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F)) :
    Vec 4 F →ₗ[F] Vec 4 F :=
  (LinearMap.snd F _ _).comp (D.comp (LinearMap.inl F _ _))

def spinXiLinear :
    ((Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F)) →ₗ[F] (Vec 4 F →ₗ[F] Vec 4 F) where
  toFun := spinXi
  map_add' A B := by
    apply LinearMap.ext
    intro v
    change ((A (0,v)).1 + (B (0,v)).1) + ((A (v,0)).2 + (B (v,0)).2) =
      ((A (0,v)).1 + (A (v,0)).2) + ((B (0,v)).1 + (B (v,0)).2)
    abel
  map_smul' s A := by
    apply LinearMap.ext
    intro v
    change s • (A (0,v)).1 + s • (A (v,0)).2 = s • ((A (0,v)).1 + (A (v,0)).2)
    rw [smul_add]

theorem spin_dyad_nonzero_xi_share_two_planes
    {ι : Type*} (b : ι → Dual F (Vec 4 F × Vec 4 F)) (c : ι → Vec 4 F × Vec 4 F)
    (hId : LinearMap.id ∈ Submodule.span F (Set.range (fun i => spinXi (spinDyad (b i) (c i)))))
    (hRank : finrank F (Submodule.span F (Set.range (fun i => spinXi (spinDyad (b i) (c i))))) ≤ 2) :
    ∃ U W : Submodule F (Vec 4 F), IsCompl U W ∧ finrank F U = 2 ∧ finrank F W = 2 ∧
      ∀ i, spinXi (spinDyad (b i) (c i)) ≠ 0 →
        spinLowerLeft (spinDyad (b i) (c i)) ∈ copyPlanePreservers U W := by
  classical
  let T (i : ι) := spinXi (spinDyad (b i) (c i))
  let L := Submodule.span F (Set.range T)
  let I : Vec 4 F →ₗ[F] Vec 4 F := LinearMap.id
  have hI : finrank F I.range = 4 := by
    change finrank F (LinearMap.id : Vec 4 F →ₗ[F] Vec 4 F).range = 4
    rw [LinearMap.range_id,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hI0 : I ≠ 0 := by
    intro h
    rw [h,LinearMap.range_zero,finrank_bot] at hI
    omega
  have hT (i : ι) : finrank F (T i).range ≤ 2 := spin_dyad_xi_rank_le_two (b i) (c i)
  have hNot (i : ι) : I ∉ Submodule.span F {T i} := by
    intro h
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    have hd := Submodule.finrank_mono (LinearMap.range_smul_le_range (T i) s)
    rw [hs,hI] at hd
    have ht := hT i
    omega
  obtain ⟨i,hi⟩ : ∃ i, T i ≠ 0 := by
    by_contra! hn
    have hL : L ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (Submodule.mem_bot F).mpr (hn i))
    exact hI0 ((Submodule.mem_bot F).mp (hL hId))
  let X := T i
  let P := Submodule.span F ({X,I} : Set (Vec 4 F →ₗ[F] Vec 4 F))
  have hP : P = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      intro A h
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact Submodule.subset_span ⟨i,rfl⟩
      · rw [Set.mem_singleton_iff.mp h]
        exact hId
    · have hDim : finrank F P = 2 := by
        change finrank F (Submodule.span F ({X,I} : Set (Vec 4 F →ₗ[F] Vec 4 F))) = 2
        rw [Submodule.span_insert,Submodule.finrank_sup_span_singleton (hNot i),
          finrank_span_singleton hi]
      rw [hDim]
      exact hRank
  obtain ⟨j,hj⟩ : ∃ j, T j ∉ Submodule.span F {X} := by
    by_contra! hn
    exact hNot i ((Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hn j)) hId)
  have hjP : T j ∈ P := hP.symm ▸ Submodule.subset_span ⟨j,rfl⟩
  obtain ⟨a,t,ha⟩ := Submodule.mem_span_pair.mp hjP
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,zero_smul,zero_add] at ha
    by_cases ht : t = 0
    · rw [ht,zero_smul] at ha
      exact hj (ha ▸ Submodule.zero_mem _)
    · have h' := hT j
      rw [← ha,LinearMap.range_smul _ _ ht,hI] at h'
      omega
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at ha
    exact hj (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)
  let r := a⁻¹ * t
  have hr : (0 : F) ≠ r := (mul_ne_zero (inv_ne_zero ha0) ht0).symm
  have hShift : X + r • I = a⁻¹ • T j := by
    rw [← ha,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ ha0,one_smul]
  have hRank0 : finrank F (X + (0 : F) • I).range ≤ 2 := by
    rw [zero_smul,add_zero]
    exact hT i
  have hRankr : finrank F (X + r • I).range ≤ 2 := by
    rw [hShift,LinearMap.range_smul _ _ (inv_ne_zero ha0)]
    exact hT j
  let U := (X + (0 : F) • I).ker
  let W := (X + r • I).ker
  obtain ⟨hUW,hU,hW,hRg0,hRgr⟩ := complementary_kernels_of_two_shift_ranks X 0 r hr hRank0 hRankr
  refine ⟨U,W,hUW,hU,hW,fun k hk => ?_⟩
  change T k ≠ 0 at hk
  have hkP : T k ∈ P := hP.symm ▸ Submodule.subset_span ⟨k,rfl⟩
  obtain ⟨s,d,hs⟩ := Submodule.mem_span_pair.mp hkP
  have hs0 : s ≠ 0 := by
    intro h
    rw [h,zero_smul,zero_add] at hs
    have hd : d ≠ 0 := fun hd => hk (by rw [← hs,hd,zero_smul])
    have h' := hT k
    rw [← hs,LinearMap.range_smul _ _ hd,hI] at h'
    omega
  let z := s⁻¹ * d
  have hZ : X + z • I = s⁻¹ • T k := by
    rw [← hs,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hs0,one_smul]
  have hZrank : finrank F (X + z • I).range ≤ 2 := by
    rw [hZ,LinearMap.range_smul _ _ (inv_ne_zero hs0)]
    exact hT k
  have hSupport (R S : Submodule F (Vec 4 F)) (hDim : finrank F R = 2)
      (hRange : (T k).range = R) (hKer : (T k).ker = S) :
      (∀ u ∈ R, spinLowerLeft (spinDyad (b k) (c k)) u ∈ R) ∧
        (∀ u ∈ S, spinLowerLeft (spinDyad (b k) (c k)) u ∈ S) := by
    have hRk : finrank F (T k).range = 2 := hRange ▸ hDim
    obtain ⟨_,hc,hb⟩ := spin_dyad_xi_rank_two_supports (b k) (c k) hRk
    refine ⟨fun u _ => ?_,fun u hu => ?_⟩
    · change b k (u,0) • (c k).2 ∈ R
      exact R.smul_mem _ (hRange ▸ hc)
    · change b k (u,0) • (c k).2 ∈ S
      rw [(hb u (hKer.symm ▸ hu)).1,zero_smul]
      exact S.zero_mem
  have hZker : (X + z • I).ker = (T k).ker := by
    rw [hZ,LinearMap.ker_smul _ _ (inv_ne_zero hs0)]
  have hZrange : (X + z • I).range = (T k).range := by
    rw [hZ,LinearMap.range_smul _ _ (inv_ne_zero hs0)]
  rcases low_rank_shift_matches_one_of_two X 0 r z hr hRank0 hRankr hZrank with he | he
  · rw [he] at hZker hZrange
    exact (hSupport W U hW (hZrange.symm.trans hRg0) hZker.symm).symm
  · rw [he] at hZker hZrange
    exact hSupport U W hU (hZrange.symm.trans hRgr) hZker.symm

end OctonionRank
