import OctonionRank.LowerBound.RadicalSingletonObstruction
import OctonionRank.LowerBound.LocalTermActivity

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem label_independent_of_five_wise
    (v : Fin 18 → Vec 8 F) (hFive : ∀ S : Finset (Fin 18), S.card = 5 →
      finrank F (labelSpan (F := F) v S) = 5)
    (S : Finset (Fin 18)) (hS : S.card ≤ 5) : LinearIndependent F (fun i : S => v i.1) := by
  classical
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simp)
  have hLI : LinearIndependent F (fun i : T => v i.1) :=
    (linearIndependent_labelSpan_card v T).mpr (hT.trans (hFive T hT).symm)
  refine hLI.comp (fun i : S => (⟨i.1,hST i.2⟩ : T)) ?_
  intro u v h
  exact Subtype.ext (congrArg (fun i : T => (i : Fin 18)) h)

private theorem two_weighted_coordinates_both_active_or_complementary_axes
    (a b u v s t : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0 ∨ v ≠ 0) (hs : s ≠ 0 ∨ t ≠ 0) (h : a*u*s + b*v*t = 0) :
    (u ≠ 0 ∧ v ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0) ∨ (u = 0 ∧ t = 0) ∨ (v = 0 ∧ s = 0) := by
  by_cases hU : u = 0
  · right; left
    have hv := hu.resolve_left (not_not.mpr hU)
    rw [hU,mul_zero,zero_mul,zero_add] at h
    exact ⟨hU,(mul_eq_zero.mp h).resolve_left (mul_ne_zero hb hv)⟩
  by_cases hV : v = 0
  · right; right
    rw [hV,mul_zero,zero_mul,add_zero] at h
    exact ⟨hV,(mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hU)⟩
  left
  refine ⟨hU,hV,?_,?_⟩
  · intro hS
    rw [hS,mul_zero,zero_add] at h
    exact (mul_ne_zero (mul_ne_zero hb hV) (hs.resolve_left (not_not.mpr hS))) h
  · intro hT
    rw [hT,mul_zero,add_zero] at h
    exact (mul_ne_zero (mul_ne_zero ha hU) (hs.resolve_right (not_not.mpr hT))) h

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_two_label_group_opposing_full_supports
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : E.card = 6) (i j : Fin 18) (hij : i ≠ j)
    (y z : Vec 8 F) (hy : y ≠ 0) (hz : z ≠ 0) (hy0 : zornNorm y = 0) (hz0 : zornNorm z = 0)
    (hY : activeVectorLabels d.b y ⊆ E ∪ {i,j}) (hZ : activeVectorLabels d.c z ⊆ E ∪ {i,j})
    (hyLoc : dot (d.b i) y ≠ 0 ∨ dot (d.b j) y ≠ 0) (hzLoc : dot (d.c i) z ≠ 0 ∨ dot (d.c j) z ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hWeighted : a * dot (d.b i) y * dot (d.c i) z + b * dot (d.b j) y * dot (d.c j) z = 0)
    (hContraction : ∀ w, dot z (zorn w y) = 0) :
    activeVectorLabels d.b y = E ∪ {i,j} ∧ activeVectorLabels d.c z = E ∪ {i,j} := by
  classical
  let Y := activeVectorLabels d.b y
  let Z := activeVectorLabels d.c z
  obtain ⟨_,hNoY,hNoZ⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  obtain ⟨hY5,hY6,hY7⟩ := hNoY y hy hy0
  obtain ⟨hZ5,hZ6,hZ7⟩ := hNoZ z hz hz0
  let D := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hY4 := zorn_nonzero_first_active_card_lower D (zornConjugate_ne_zero hy)
  rw [zorn_swapFirstSecond_active d y] at hY4
  change 4 ≤ Y.card at hY4
  change Y.card ≠ 5 at hY5
  change Y.card ≠ 6 at hY6
  change Y.card ≠ 7 at hY7
  let D' := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hzI : polarDualCoordinates z ≠ 0 := fun he => by
    have h := congrArg polarDualCoordinates he
    rw [polarDualCoordinates_involutive] at h
    exact hz (h.trans polarDualCoordinatesLinear.map_zero)
  have hZ4 := zorn_nonzero_first_active_card_lower D' (zornConjugate_ne_zero hzI)
  rw [(zorn_cycle_output_to_first_supports d 0 y z).1] at hZ4
  change 4 ≤ Z.card at hZ4
  change Z.card ≠ 5 at hZ5
  change Z.card ≠ 6 at hZ6
  change Z.card ≠ 7 at hZ7
  have hNoTwoShort (hYa : Y.card = 4) (hZa : Z.card = 4) : False := by
    have hLI := label_independent_of_five_wise d.a hA.five Y (by omega)
    have hDis := zorn_opposing_supports_disjoint_of_zero_contraction d y z hLI hContraction
    exact zorn_second_output_short_supports_intersect d y z hy hz hy0 hz0 hYa hZa hDis.symm
  have drop_left (A : Finset (Fin 18)) (i j : Fin 18) (hA : A ⊆ E ∪ {i,j}) (hMiss : i ∉ A) : A.card ≤ 7 := by
    have hSub : A ⊆ E ∪ {j} := by
      intro k hk
      rcases Finset.mem_union.mp (hA hk) with he | he
      · exact Finset.mem_union_left _ he
      · rw [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact (hMiss hk).elim
        · exact Finset.mem_union_right _ he
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by simp [hE]))
  have hAll : dot (d.b i) y ≠ 0 ∧ dot (d.b j) y ≠ 0 ∧ dot (d.c i) z ≠ 0 ∧ dot (d.c j) z ≠ 0 := by
    rcases two_weighted_coordinates_both_active_or_complementary_axes a b _ _ _ _ ha hb hyLoc hzLoc hWeighted with
      h | ⟨hB0,hC0⟩ | ⟨hB0,hC0⟩
    · exact h
    · exfalso
      have hFirst := drop_left Y i j hY (fun h => (mem_activeVectorLabels _ _ _).mp h hB0)
      have hSecond := drop_left Z j i (by simpa only [Finset.pair_comm] using hZ)
        (fun h => (mem_activeVectorLabels _ _ _).mp h hC0)
      exact hNoTwoShort (by omega) (by omega)
    · exfalso
      have hFirst := drop_left Y j i (by simpa only [Finset.pair_comm] using hY)
        (fun h => (mem_activeVectorLabels _ _ _).mp h hB0)
      have hSecond := drop_left Z i j hZ (fun h => (mem_activeVectorLabels _ _ _).mp h hC0)
      exact hNoTwoShort (by omega) (by omega)
  have hCommonY : i ∈ Y := (mem_activeVectorLabels _ _ _).mpr hAll.1
  have hCommonZ : i ∈ Z := (mem_activeVectorLabels _ _ _).mpr hAll.2.2.1
  have hYnot4 : Y.card ≠ 4 := fun h => by
    have hLI := label_independent_of_five_wise d.a hA.five Y (by omega)
    have hD := zorn_opposing_supports_disjoint_of_zero_contraction d y z hLI hContraction
    exact Finset.disjoint_left.mp hD hCommonY hCommonZ
  have hZnot4 : Z.card ≠ 4 := fun h => by
    have hLI := label_independent_of_five_wise d.a hA.five Z (by omega)
    have h := zorn_contraction_zero_coefficients_on_output_activity d y z hLI hContraction
    exact Finset.disjoint_left.mp h hCommonY hCommonZ
  have hCard : (E ∪ {i,j}).card ≤ 8 := (Finset.card_union_le _ _).trans (by simp [hE,hij])
  change Y = E ∪ {i,j} ∧ Z = E ∪ {i,j}
  exact ⟨Finset.eq_of_subset_of_card_le hY (by omega),Finset.eq_of_subset_of_card_le hZ (by omega)⟩

set_option maxHeartbeats 600000 in
theorem zorn_reducible_pair_supplies_full_opposing_supports
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : E.card = 6) (p q x : Vec 8 F)
    (hp : p ≠ 0) (hSep : ∀ s : F, x ≠ s • p)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hx0 : zornNorm x = 0)
    (hpq : zornPolar p q = 1) (hpx : zornPolar p x = 0)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) x = 0)
    (hNoZero : ∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) x ≠ 0)
    [DecidableEq F] :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
    A.card = 2 → ∃ (y z : Vec 8 F), y ∈ labelKernel d.b (activeLabels d x) ∧
      z ∈ labelKernel d.c (activeLabels d x) ∧
      activeVectorLabels d.b y = E ∪ A ∧ activeVectorLabels d.c z = E ∪ A := by
  classical
  dsimp only
  intro hAc
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let K := L \ A
  let Y := labelKernel d.b K
  let Z := labelKernel d.c K
  change A.card = 2 at hAc
  obtain ⟨hDim,hY,hZ,hSuppY,hSuppZ⟩ := zorn_reducible_group_opposing_kernels d E hE p q x hp hSep
    hp0 hq0 hx0 hpq hpx hEz hNoZero
  change finrank F Y + finrank F Z = A.card at hDim
  rw [hAc] at hDim
  obtain ⟨hYdim,hZdim⟩ := zorn_two_term_group_opposing_dimensions d hA hB hC Y Z E A
    hE hAc hDim hY hZ hSuppY hSuppZ
  obtain ⟨y',hy'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Y)).mp (by omega)
  obtain ⟨z',hz'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Z)).mp (by omega)
  let y : Vec 8 F := y'.1
  let z : Vec 8 F := z'.1
  have hy : y ∈ Y := y'.2
  have hz : z ∈ Z := z'.2
  have hy0 : y ≠ 0 := fun he => hy' (Subtype.ext he)
  have hz0 : z ≠ 0 := fun he => hz' (Subtype.ext he)
  obtain ⟨i,j,hij,hPair⟩ := Finset.card_eq_two.mp hAc
  have hi : i ∈ A := by simp [hPair]
  have hj : j ∈ A := by simp [hPair]
  have hQ (k : Fin 18) (hk : k ∈ A) : dot (d.a k) q ≠ 0 := by
    obtain ⟨hkL,hkp,hkx⟩ := Finset.mem_filter.mp hk
    rcases hNoZero k (Finset.mem_sdiff.mp hkL).2 with h | h | h
    · exact (h hkp).elim
    · exact h
    · exact (h hkx).elim
  have hP : activeLabels d p ⊆ K := fun k hk => by
    have h := (mem_activeLabels _ _ _).mp hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hE' => h (hEz _ hE').1⟩,?_⟩
    exact fun hA' => h (Finset.mem_filter.mp hA').2.1
  have hX : activeLabels d x ⊆ K := fun k hk => by
    have h := (mem_activeLabels _ _ _).mp hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hE' => h (hEz _ hE').2.2⟩,?_⟩
    exact fun hA' => h (Finset.mem_filter.mp hA').2.2
  have hCon (w : Vec 8 F) : dot z (zorn w y) = 0 := by
    have h := zorn_pencil_opposing_kernels_contract_zero d p x hp hSep hp0 hx0 hpx K hP hX w y z hy hz
    simpa only [dot,mul_comm] using h
  have hYAc : activeVectorLabels d.b y ⊆ E ∪ A := fun k hk =>
    hSuppY ((mem_subspaceSupport _ _ _).mpr ⟨y,hy,(mem_activeVectorLabels _ _ _).mp hk⟩)
  have hZAc : activeVectorLabels d.c z ⊆ E ∪ A := fun k hk =>
    hSuppZ ((mem_subspaceSupport _ _ _).mpr ⟨z,hz,(mem_activeVectorLabels _ _ _).mp hk⟩)
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  have hLocal (k : Fin 18) (hk : k ∈ E) : dot (d.a k) (p+q) = 0 := by
    change dotLinear (d.a k) (p+q) = 0
    rw [map_add,show dotLinear (d.a k) p = 0 from (hEz _ hk).1,
      show dotLinear (d.a k) q = 0 from (hEz _ hk).2.1,zero_add]
  have hyLoc : dot (d.b i) y ≠ 0 ∨ dot (d.b j) y ≠ 0 := by
    obtain ⟨k,hk,he⟩ := zorn_local_nonzero_input_has_activity d E (p+q) hReg hLocal y hy0
    have hkA := (Finset.mem_union.mp (hYAc he)).resolve_left hk
    rw [hPair,Finset.mem_insert,Finset.mem_singleton] at hkA
    rcases hkA with h | h
    · exact Or.inl ((mem_activeVectorLabels _ _ _).mp (h ▸ he))
    · exact Or.inr ((mem_activeVectorLabels _ _ _).mp (h ▸ he))
  have hzLoc : dot (d.c i) z ≠ 0 ∨ dot (d.c j) z ≠ 0 := by
    obtain ⟨k,hk,he⟩ := zorn_local_nonzero_output_has_activity d E (p+q) hReg hLocal z hz0
    have hkA := (Finset.mem_union.mp (hZAc he)).resolve_left hk
    rw [hPair,Finset.mem_insert,Finset.mem_singleton] at hkA
    rcases hkA with h | h
    · exact Or.inl ((mem_activeVectorLabels _ _ _).mp (h ▸ he))
    · exact Or.inr ((mem_activeVectorLabels _ _ _).mp (h ▸ he))
  have hWt : dot (d.a i) q * dot (d.b i) y * dot (d.c i) z +
      dot (d.a j) q * dot (d.b j) y * dot (d.c j) z = 0 := by
    have he := hCon q
    change dotLinear z (zorn q y) = 0 at he
    rw [zorn_evaluated_term_sum d,map_sum] at he
    have hEq (k : Fin 18) : dotLinear z (d.c k) = dot (d.c k) z := by
      change dot z (d.c k) = _
      simp only [dot,mul_comm]
    simp only [map_smul,smul_eq_mul,hEq] at he
    rw [← Finset.sum_subset (Finset.subset_univ A) (f := fun k =>
        dot (d.a k) q * dot (d.b k) y * dot (d.c k) z) (by
        intro k _ hk
        by_cases he : k ∈ E
        · rw [(hEz _ he).2.1,zero_mul,zero_mul]
        · have hyz : dot (d.b k) y = 0 := by
            by_contra hn
            rcases Finset.mem_union.mp (hYAc ((mem_activeVectorLabels _ _ _).mpr hn)) with h | h
            · exact he h
            · exact hk h
          rw [hyz,mul_zero,zero_mul])] at he
    rwa [hPair,Finset.sum_insert (by simpa using hij),Finset.sum_singleton] at he
  have ⟨hySupp,hzSupp⟩ := zorn_two_label_group_opposing_full_supports d hA hB hC E hE i j hij
    y z hy0 hz0 (hY y hy) (hZ z hz) (hPair ▸ hYAc) (hPair ▸ hZAc) hyLoc hzLoc _ _ (hQ _ hi) (hQ _ hj) hWt hCon
  refine ⟨y,z,(mem_labelKernel _ _ _).mpr (fun i hi => (mem_labelKernel _ _ _).mp hy i (hX hi)),
    (mem_labelKernel _ _ _).mpr (fun i hi => (mem_labelKernel _ _ _).mp hz i (hX hi)),?_⟩
  change activeVectorLabels d.b y = E ∪ A ∧ activeVectorLabels d.c z = E ∪ A
  rw [hPair]
  exact ⟨hySupp,hzSupp⟩

end OctonionRank
