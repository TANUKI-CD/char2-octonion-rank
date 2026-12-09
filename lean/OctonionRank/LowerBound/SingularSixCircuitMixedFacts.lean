import OctonionRank.LowerBound.SingularSixCircuitMixedModes

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F]

section Facts

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- A two-dimensional space of second inputs surviving the local labels outside `J` forces `J` to
have at least two labels. -/
theorem zorn_local_second_loss_card [Infinite F] (L J : Finset (Fin 18)) (hJ : J ⊆ L) (hL : L.card = 12)
    (h2 : 2 ≤ finrank F (labelKernel d.b (L \ J))) : 2 ≤ J.card := by
  let G := (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hGa : G.a = d.b := zorn_cycle_cycle_a d
  have h := zorn_two_subspace_support_lower G (labelKernel d.b (L \ J)) h2
  rw [hGa] at h
  have hsub := Finset.card_le_card (subspaceSupport_labelKernel_subset d.b (L \ J))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_sdiff_of_subset hJ,hL] at hsub
  have := Finset.card_le_card hJ
  omega

/-- The canonical point `W x` is active exactly on the local labels not vanishing at `x`. -/
theorem canonical_activeLabels (x : Fin 3 → F) :
    activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
      (canonicalLocal d).filter (fun t => dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) ≠ 0) := by
  ext t
  simp only [mem_activeLabels,Finset.mem_filter]
  constructor
  · intro h
    exact ⟨(mem_subspaceSupport _ _ _).mpr ⟨_,⟨x,rfl⟩,h⟩,h⟩
  · exact fun h => h.2

/-- The full contraction with the missing second line `e₆` vanishes on the vector four-space. -/
theorem zorn_e6_contraction_zero (x y z : Vec 8 F) (hy : ∀ i : Fin 8, i ≠ 6 → y i = 0)
    (hz : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 6 = 0) : dot (zorn x y) z = 0 := by
  obtain ⟨h0,h1,h2,h6⟩ := hz
  simp [dot,zorn,Fin.sum_univ_succ,hy 0 (by decide),hy 1 (by decide),hy 2 (by decide),
    hy 3 (by decide),hy 4 (by decide),hy 5 (by decide),hy 7 (by decide),h0,h1,h2,h6]

/-- The vector four-space is totally singular. -/
theorem zornNorm_of_vector_coords (z : Vec 8 F) (hz : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 6 = 0) :
    zornNorm z = 0 := by
  obtain ⟨h0,h1,h2,h6⟩ := hz
  simp [zornNorm,h0,h1,h2,h6]

/-- The scalar-pairing four-space is totally singular. -/
theorem zornNorm_of_scalar_coords (y : Vec 8 F) (hy : y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 7 = 0) :
    zornNorm y = 0 := by
  obtain ⟨h1,h2,h3,h7⟩ := hy
  simp [zornNorm,h1,h2,h3,h7]

/-- For a circuit `S` whose labels are all active on a second input `y₀`, an output covector
contracting to zero with `y₀` against every first input vanishes on all of `S` as soon as it
vanishes on one label of `S`. -/
theorem zorn_circuit_contraction_all_or_none (S : Finset (Fin 18)) (hS : ZornSixLabelCircuit d.a S)
    (y0 z : Vec 8 F) (hy0L : ∀ t ∉ S, dot (d.b t) y0 = 0) (hy0S : ∀ t ∈ S, dot (d.b t) y0 ≠ 0)
    (hContr : ∀ x, dot (zorn x y0) z = 0) (t0 : Fin 18) (ht0 : t0 ∈ S)
    (hz0 : dot (d.c t0) z = 0) : ∀ t ∈ S, dot (d.c t) z = 0 := by
  let R := S.erase t0
  have hLI : LinearIndependent F (fun i : R => d.a i.1) := by
    rw [linearIndependent_labelSpan_card,hS.2.2 t0 ht0,Finset.card_erase_of_mem ht0,hS.1]
  let μ (t : Fin 18) := dot (d.b t) y0 * dot (d.c t) z
  have hOut (t : Fin 18) (ht : t ∉ R) : μ t = 0 := by
    by_cases hS' : t ∈ S
    · have : t = t0 := by by_contra hne; exact ht (Finset.mem_erase.mpr ⟨hne,hS'⟩)
      subst this; simp [μ,hz0]
    · simp [μ,hy0L t hS']
  have hVec : ∑ i : R, μ i.1 • d.a i.1 = 0 := by
    funext j
    have h := hContr (Pi.single j 1)
    rw [zorn_dot_decomposition d] at h
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [Finset.sum_coe_sort R (fun i => μ i * d.a i j)]
    rw [Finset.sum_subset (f := fun i => μ i * d.a i j) (Finset.subset_univ R)
      (fun t _ ht => by rw [hOut t ht,zero_mul])]
    rw [← h]
    apply Finset.sum_congr rfl
    intro t _
    simp only [μ,dot,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true]
    ring
  have hz := (Fintype.linearIndependent_iff.mp hLI) (fun i => μ i.1) hVec
  intro t ht
  by_cases htt : t = t0
  · rw [htt]; exact hz0
  · have := hz ⟨t,Finset.mem_erase.mpr ⟨htt,ht⟩⟩
    exact (mul_eq_zero.mp this).resolve_left (hy0S t ht)

end Facts

/-- The scalar-pairing four-space. -/
def scalarPairingSpace : Submodule F (Vec 8 F) where
  carrier := {y | y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 7 = 0}
  add_mem' ha hb := by
    obtain ⟨a1,a2,a3,a7⟩ := ha; obtain ⟨b1,b2,b3,b7⟩ := hb
    simp [a1,a2,a3,a7,b1,b2,b3,b7]
  zero_mem' := by simp
  smul_mem' c y hy := by obtain ⟨h1,h2,h3,h7⟩ := hy; simp [h1,h2,h3,h7]

theorem scalarPairingSpace_finrank_le : finrank F (scalarPairingSpace (F := F)) ≤ 4 := by
  let s : Set (Vec 8 F) := {Pi.single 0 1,Pi.single 4 1,Pi.single 5 1,Pi.single 6 1}
  have hle : (scalarPairingSpace (F := F)) ≤ Submodule.span F s := by
    intro y hy
    obtain ⟨h1,h2,h3,h7⟩ := hy
    have hy : y = y 0 • Pi.single 0 1 + y 4 • Pi.single 4 1 + y 5 • Pi.single 5 1 + y 6 • Pi.single 6 1 := by
      funext i; fin_cases i <;> simp [h1,h2,h3,h7]
    rw [hy]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s]))
  calc finrank F (scalarPairingSpace (F := F)) ≤ finrank F (Submodule.span F s) := Submodule.finrank_mono hle
    _ ≤ 4 := by
      have := finrank_span_le_card (R := F) s
      refine this.trans ?_
      simp only [s,Set.toFinset_insert,Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (Pi.single 4 1 : Vec 8 F) {Pi.single 5 1,Pi.single 6 1}
        have := Finset.card_insert_le (Pi.single 5 1 : Vec 8 F) {Pi.single 6 1}
        simp at *; omega)

theorem exists_ne_zero_ker_functional (K : Submodule F (Vec 8 F)) (φ : Vec 8 F →ₗ[F] F)
    (h : 2 ≤ finrank F K) : ∃ z ∈ K, z ≠ 0 ∧ φ z = 0 := by
  have h1 := (φ.domRestrict K).finrank_range_add_finrank_ker
  have h2 : finrank F (LinearMap.range (φ.domRestrict K)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (φ.domRestrict K)); simpa using this
  obtain ⟨⟨⟨z,hzK⟩,hz⟩,hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := LinearMap.ker (φ.domRestrict K))).mp (by omega)
  refine ⟨z,hzK,fun h0 => hne ?_,hz⟩
  apply Subtype.ext; apply Subtype.ext; exact h0

theorem exists_ne_zero_of_finrank_pos (K : Submodule F (Vec 8 F)) (h : 1 ≤ finrank F K) :
    ∃ z ∈ K, z ≠ 0 := by
  obtain ⟨⟨z,hz⟩,hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := K)).mp (by omega)
  exact ⟨z,hz,fun h0 => hne (Subtype.ext h0)⟩

section Mixed

variable [CharP F 2] [IsAlgClosed F] (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
  (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
  (hS : ZornSixLabelCircuit d.a S) (hL : canonicalLocal d = Finset.univ \ S)
  (y0 : Vec 8 F) (hy0 : y0 ≠ 0) (hy0Q : zornNorm y0 = 0)
  (hy0L : ∀ t ∉ S, dot (d.b t) y0 = 0) (hy0c : ∀ i : Fin 8, i ≠ 6 → y0 i = 0)

include hL in
theorem local_disjoint_circuit (t : Fin 18) (ht : t ∈ canonicalLocal d) : t ∉ S := by
  rw [hL] at ht; exact (Finset.mem_sdiff.mp ht).2

include h12 h5 hS hL hy0 hy0Q in
/-- Six-term case: no nonzero null output covector supported on at most five local labels. -/
theorem mixed_six_no_short_output (hy0S : activeVectorLabels d.b y0 = S)
    (z : Vec 8 F) (hz : z ≠ 0) (hz0 : zornNorm z = 0)
    (hsub : activeVectorLabels d.c z ⊆ canonicalLocal d) (hcard : (activeVectorLabels d.c z).card ≤ 5) :
    False := by
  obtain ⟨D,x,hx,hx0,hxD⟩ := zorn_output_as_first d z hz hz0
  obtain ⟨h4,h5',_⟩ := zorn_null_activity_bounds h12 h5 D x hx hx0
  rw [hxD] at h4 h5'
  obtain ⟨E,x',y',hx',hx'0,hy',hy'0,hxE,hyE⟩ := zorn_output_second_pair d z y0 hz hz0 hy0 hy0Q
  obtain ⟨hEA,_,hEC⟩ := zorn_five_wise_all_modes h5 E
  apply zorn_short_six_opposite_supports_intersect E hx' hy' hx'0 hy'0 (by rw [hxE]; omega)
    (by rw [hyE,hy0S,hS.1]) hEA hEC
  rw [hxE,hyE,hy0S,Finset.disjoint_left]
  intro t ht htS
  exact local_disjoint_circuit d S hL t (hsub ht) htS

include h12 h5 hS hL hy0 hy0Q hy0L hy0c in
/-- Six-term case: output defects of pencil groups. -/
theorem mixed_six_output_loss (hy0S : activeVectorLabels d.b y0 = S)
    (hcL : finrank F (labelKernel d.c (canonicalLocal d)) = 0)
    (J : Finset (Fin 18)) (hJ : J ⊆ canonicalLocal d) {x₁ x₂ : Fin 3 → F} (hx : MinorIndependent x₁ x₂)
    (h₁ : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁) = 0)
    (h₂ : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂) = 0)
    (hJ4 : J.card ≤ 4) :
    finrank F (labelKernel d.c (canonicalLocal d \ J)) ≤ 1 ∧
      (J.card = 1 → finrank F (labelKernel d.c (canonicalLocal d \ J)) = 0) := by
  obtain ⟨_,_,_,hzc⟩ := zorn_local_pencil_kernels d J hx h₁ h₂
  have hy0Sne (t : Fin 18) (ht : t ∈ S) : dot (d.b t) y0 ≠ 0 := by
    rw [← hy0S] at ht; exact (mem_activeVectorLabels _ _ _).mp ht
  obtain ⟨t0,ht0⟩ : S.Nonempty := Finset.card_pos.mp (by rw [hS.1]; decide)
  -- a covector of the kernel vanishing at one circuit label vanishes on the whole circuit
  have hAll (z : Vec 8 F) (hz : z ∈ labelKernel d.c (canonicalLocal d \ J)) (t1 : Fin 18) (ht1 : t1 ∈ S)
      (h0 : dot (d.c t1) z = 0) : activeVectorLabels d.c z ⊆ J := by
    have hS0 := zorn_circuit_contraction_all_or_none d S hS y0 z hy0L hy0Sne
      (fun x => zorn_e6_contraction_zero x y0 z hy0c (hzc z hz)) t1 ht1 h0
    intro t ht
    have ht' := (mem_activeVectorLabels _ _ _).mp ht
    by_contra htJ
    by_cases htS : t ∈ S
    · exact ht' (hS0 t htS)
    · have htL : t ∈ canonicalLocal d := by rw [hL]; simp [htS]
      exact ht' ((mem_labelKernel _ _ _).mp hz t (Finset.mem_sdiff.mpr ⟨htL,htJ⟩))
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨z,hz,hz0,hzt⟩ := exists_ne_zero_ker_functional (labelKernel d.c (canonicalLocal d \ J))
      (dotLinear (d.c t0)) (by omega)
    have hsub := hAll z hz t0 ht0 hzt
    exact mixed_six_no_short_output h12 h5 d S hS hL y0 hy0 hy0Q hy0S z hz0
      (zornNorm_of_vector_coords z (hzc z hz)) (hsub.trans hJ)
      ((Finset.card_le_card hsub).trans (by omega))
  · intro h1
    by_contra hne
    obtain ⟨z,hz,hz0⟩ := exists_ne_zero_of_finrank_pos (labelKernel d.c (canonicalLocal d \ J)) (by omega)
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hzero : ∃ t1 ∈ S, dot (d.c t1) z = 0
    · obtain ⟨t1,ht1,h0⟩ := hzero
      have hsub := hAll z hz t1 ht1 h0
      exact mixed_six_no_short_output h12 h5 d S hS hL y0 hy0 hy0Q hy0S z hz0
        (zornNorm_of_vector_coords z (hzc z hz)) (hsub.trans hJ)
        ((Finset.card_le_card hsub).trans (by simp))
    · push Not at hzero
      have htz : dot (d.c t) z ≠ 0 := by
        intro h0
        have hzL : z ∈ labelKernel d.c (canonicalLocal d) := by
          refine (mem_labelKernel _ _ _).mpr (fun s hs => ?_)
          by_cases hst : s = t
          · rw [hst]; exact h0
          · exact (mem_labelKernel _ _ _).mp hz s (Finset.mem_sdiff.mpr ⟨hs,by simpa using hst⟩)
        have : finrank F (labelKernel d.c (canonicalLocal d)) ≥ 1 := by
          have := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzL))
          rw [finrank_span_singleton hz0] at this; exact this
        omega
      have hsupp : activeVectorLabels d.c z = insert t S := by
        ext s
        rw [mem_activeVectorLabels,Finset.mem_insert]
        constructor
        · intro hs
          by_contra hns
          push Not at hns
          have hsL : s ∈ canonicalLocal d := by rw [hL]; simp [hns.2]
          exact hs ((mem_labelKernel _ _ _).mp hz s (Finset.mem_sdiff.mpr ⟨hsL,by simp [hns.1]⟩))
        · rintro (rfl | hs)
          · exact htz
          · exact hzero s hs
      have htS : t ∉ S := local_disjoint_circuit d S hL t (hJ (Finset.mem_singleton_self t))
      obtain ⟨D,x,hx,hx0,hxD⟩ := zorn_output_as_first d z hz0 (zornNorm_of_vector_coords z (hzc z hz))
      obtain ⟨_,_,h7⟩ := zorn_null_activity_bounds h12 h5 D x hx hx0
      apply h7
      rw [hxD,hsupp,Finset.card_insert_of_notMem htS,hS.1]

include hL hy0L in
theorem mixed_y0_support_sub : activeVectorLabels d.b y0 ⊆ S := by
  intro t ht
  by_contra htS
  exact (mem_activeVectorLabels _ _ _).mp ht (hy0L t htS)

include hL in
theorem mixed_point_support_sub (x : Fin 3 → F) :
    activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) ⊆ canonicalLocal d := by
  rw [canonical_activeLabels]; exact Finset.filter_subset _ _

include hL in
theorem mixed_point_disjoint (x : Fin 3 → F) :
    Disjoint (activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)) S := by
  rw [Finset.disjoint_left]
  intro t ht htS
  exact local_disjoint_circuit d S hL t (mixed_point_support_sub d S hL x ht) htS

include h12 h5 in
/-- Activities of points of the canonical three-space. -/
theorem mixed_point_activity (x : Fin 3 → F) (hx : x ≠ 0) :
    let A := activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)
    4 ≤ A.card ∧ A.card ≠ 5 ∧ A.card ≠ 7 := by
  obtain ⟨hw,hw0⟩ := canonical_point_props x hx
  exact zorn_null_activity_bounds h12 h5 d _ hw hw0

include h5 hS hL hy0 hy0Q hy0L in
/-- Six-term case: no point of the canonical three-space has activity four. -/
theorem mixed_six_point_not_four (hy0S : activeVectorLabels d.b y0 = S) (x : Fin 3 → F) (hx : x ≠ 0) :
    (activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)).card ≠ 4 := by
  intro h4
  obtain ⟨hw,hw0⟩ := canonical_point_props x hx
  obtain ⟨hA,_,hC⟩ := zorn_five_wise_all_modes h5 d
  apply zorn_short_six_opposite_supports_intersect d hw hy0 hw0 hy0Q h4 (by rw [hy0S,hS.1]) hA hC
  rw [hy0S]; exact mixed_point_disjoint d S hL x

include h5 hL hy0 hy0Q hy0L in
/-- Four-term case: every point of the canonical three-space has at least nine active labels. -/
theorem mixed_four_point_activity (h12 : ZornSingularThreeUsesTwelve F)
    (hy04 : (activeVectorLabels d.b y0).card = 4) (x : Fin 3 → F) (hx : x ≠ 0) :
    9 ≤ (activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)).card := by
  obtain ⟨hw,hw0⟩ := canonical_point_props x hx
  let w := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x
  obtain ⟨h4,h5',h7⟩ := mixed_point_activity h12 h5 d x hx
  change 4 ≤ (activeLabels d w).card at h4
  change (activeLabels d w).card ≠ 5 at h5'
  change (activeLabels d w).card ≠ 7 at h7
  have hDis : Disjoint (activeLabels d w) (activeVectorLabels d.b y0) :=
    Finset.disjoint_of_subset_right (mixed_y0_support_sub d S hL y0 hy0L) (mixed_point_disjoint d S hL x)
  have n4 : (activeLabels d w).card ≠ 4 := fun h =>
    zorn_opposite_short_supports_intersect d hw hy0 hw0 hy0Q h hy04 hDis
  obtain ⟨E,x',y',hx',hx'0,hy',hy'0,hxE,hyE⟩ := zorn_second_first_pair d y0 w hy0 hy0Q hw hw0
  obtain ⟨hEA,hEB,hEC⟩ := zorn_five_wise_all_modes h5 E
  have hDisE : Disjoint (activeLabels E x') (activeVectorLabels E.b y') := by
    rw [hxE,hyE]; exact hDis.symm
  have n6 : (activeLabels d w).card ≠ 6 := fun h =>
    zorn_short_six_opposite_supports_intersect E hx' hy' hx'0 hy'0 (by rw [hxE]; exact hy04)
      (by rw [hyE]; exact h) hEA hEC hDisE
  have n8 : (activeLabels d w).card ≠ 8 := fun h =>
    zorn_short_eight_opposite_supports_intersect_of_five_wise E hx' hy' hx'0 hy'0 (by rw [hxE]; exact hy04)
      (by rw [hyE]; exact h) hEA hEB hEC hDisE
  change 9 ≤ (activeLabels d w).card
  omega

end Mixed

end OctonionRank
