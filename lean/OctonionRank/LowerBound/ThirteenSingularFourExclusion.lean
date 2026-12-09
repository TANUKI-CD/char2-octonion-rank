import OctonionRank.LowerBound.ThirteenSingularFourTransport
import OctonionRank.Reductions.MinimalConciseness
import OctonionRank.Statements.ExclusionStatements

/-! **No totally singular four-space with thirteen active labels.** In a length-eighteen
decomposition of the Zorn tensor over an algebraically closed field of characteristic two, no
totally singular four-dimensional first-input space is active on exactly thirteen labels.

After transport to the standard four-space, minimality puts the thirteen local output factors
in the hyperplane `v₇ = 0`. The local structure gives a totally singular three-space of scalar
second inputs active on at most six local labels. The singular three-space bound eleven forces
all five other labels to be active there and the second-mode restriction to be minimal, which
puts the remaining output factors in the same hyperplane, contradicting conciseness. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

/-- If a restriction has rank at least the number of its active labels, those labels' output
factors lie in every subspace containing the restricted outputs. -/
theorem restricted_outputs_mem {n : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (V : Matrix (Fin 8) (Fin n) F) (U : Submodule F (Vec 8 F))
    (hU : ∀ x y, zorn (V.mulVec x) y ∈ U)
    (hrank : (subspaceSupport d.a (LinearMap.range V.mulVecLin)).card ≤
      tensorRank (restrictTensor zornTensor V)) :
    ∀ t ∈ subspaceSupport d.a (LinearMap.range V.mulVecLin), d.c t ∈ U := by
  classical
  set S := subspaceSupport d.a (LinearMap.range V.mulVecLin)
  have hzero : ∀ t, t ∉ S → ∀ i, (d.restrict V).a t i = 0 := by
    intro t ht i
    have hk : t ∈ killedTerms d V := by
      rw [killedTerms_compl_subspaceSupport]
      simp [S, ht]
    simp only [killedTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hk i
  let dR := (d.restrict V).retain S hzero
  have hle := tensorRank_le dR
  have heq : tensorRank (restrictTensor zornTensor V) = S.card := le_antisymm hle hrank
  intro t ht
  have := output_factor_mem_of_minimal dR heq U (fun x y => by
    rw [eval_restrictTensor, eval_zornTensor]
    exact hU x y) (S.equivFin ⟨t, ht⟩)
  simpa [dR, Decomposition.retain, Decomposition.restrict] using this

/-- Second-mode activity becomes first-mode activity of the swapped decomposition. -/
theorem subspaceSupport_swapped (d d' : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hd' : ∀ t x, dot (d'.a t) x = dot (d.b t) (zornConjugate x)) (W : Submodule F (Vec 8 F)) :
    subspaceSupport d'.a (W.map zornConjugateLinear) = subspaceSupport d.b W := by
  ext t
  rw [mem_subspaceSupport, mem_subspaceSupport]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
    refine ⟨x, hx, ?_⟩
    change dot (d'.a t) (zornConjugate x) ≠ 0 at hne
    rwa [hd', zornConjugate_involutive] at hne
  · rintro ⟨x, hx, hne⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    change dot (d'.a t) (zornConjugate x) ≠ 0
    rwa [hd', zornConjugate_involutive]

theorem totallySingular_map_conjugate {W : Submodule F (Vec 8 F)} (hW : TotallySingular W) :
    TotallySingular (W.map zornConjugateLinear) := by
  rintro _ ⟨x, hx, rfl⟩
  change zornNorm (zornConjugate x) = 0
  rw [zornNorm_conjugate]
  exact hW x hx

theorem finrank_map_conjugate (W : Submodule F (Vec 8 F)) :
    finrank F (W.map zornConjugateLinear) = finrank F W := by
  apply LinearEquiv.finrank_eq
  exact (Submodule.equivMapOfInjective _ (fun x y h => by
    have h' : zornConjugate x = zornConjugate y := h
    have := congrArg zornConjugate h'
    simpa [zornConjugate_involutive] using this) W).symm

/-- The singular three-space bound eleven for second-mode activity. -/
theorem zorn_singular_three_second_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (Y : Submodule F (Vec 8 F)) (hY3 : finrank F Y = 3) (hYs : TotallySingular Y) :
    11 ≤ (subspaceSupport d.b Y).card := by
  obtain ⟨d', hd', -⟩ := exists_swapped_decomposition d
  rw [← subspaceSupport_swapped d d' hd' Y]
  exact zorn_singular_three_subspace_support_lower d' _ (by rw [finrank_map_conjugate, hY3])
    (totallySingular_map_conjugate hYs)

/-- The contradiction on the standard totally singular four-space. -/
theorem zorn_standard_singular_four_not_thirteen [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (h13 : (SingularFourLocal.active d).card = 13) : False := by
  classical
  let A := (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F)
  let O : Submodule F (Vec 8 F) := LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin 8 => F) 7)
  -- the thirteen local output factors lie in `O`
  have hloc : ∀ t ∈ SingularFourLocal.active d, d.c t 7 = 0 := by
    intro t ht
    have := restricted_outputs_mem d A O (fun x y => by
      change zorn (A.mulVec x) y 7 = 0
      rw [canonicalSingularFour_mulVec]
      simp [zorn]) (by
        change (SingularFourLocal.active d).card ≤ _
        rw [h13]
        exact canonicalSingularFour_lower) t ht
    exact this
  -- a small totally singular three-space of scalar second inputs
  obtain ⟨Y₄, hY₄, hcount⟩ := SingularFourLocal.exists_small_scalar_space h13
  let Y := Y₄.map singularFourScalarInput
  have hSinj : Function.Injective (singularFourScalarInput : Vec 4 F →ₗ[F] Vec 8 F) := by
    intro p q h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 4
    · exact congrFun h 5
    · exact congrFun h 6
  have hY3 : finrank F Y = 3 := by
    rw [← hY₄]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hSinj Y₄).symm
  have hYs : TotallySingular Y := by
    rintro _ ⟨p, -, rfl⟩
    simp [singularFourScalarInput, zornNorm]
  set S₂ := subspaceSupport d.b Y with hS₂
  have h11 : 11 ≤ S₂.card := zorn_singular_three_second_support_lower d Y hY3 hYs
  have hloc6 : (S₂.filter fun t => t ∈ SingularFourLocal.active d).card ≤ 6 := by
    refine (Finset.card_le_card ?_).trans hcount
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.2, ?_⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hne⟩ := (mem_subspaceSupport _ _ _).mp ht.1
    exact ⟨p, hp, hne⟩
  have hcompl : (Finset.univ.filter fun t => t ∉ SingularFourLocal.active d).card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun t => t ∈ SingularFourLocal.active d)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, h13, Finset.card_univ,
      Fintype.card_fin] at h
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := S₂)
    (fun t => t ∈ SingularFourLocal.active d)
  have hout : (S₂.filter fun t => t ∉ SingularFourLocal.active d).card ≤ 5 := by
    rw [← hcompl]
    apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2
  have hall_out : ∀ t, t ∉ SingularFourLocal.active d → t ∈ S₂ := by
    intro t ht
    by_contra hnot
    have hsub : (S₂.filter fun t => t ∉ SingularFourLocal.active d) ⊂
        Finset.univ.filter fun t => t ∉ SingularFourLocal.active d := by
      refine Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.mpr ⟨t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      · simp [ht]
      · simp [hnot]
    have := Finset.card_lt_card hsub
    omega
  have hS₂card : S₂.card ≤ 11 := by omega
  -- minimality of the second-mode restriction to `Y`
  obtain ⟨d', hd', hdc'⟩ := exists_swapped_decomposition d
  obtain ⟨V, hV, -⟩ := exists_basis_columns (Y.map zornConjugateLinear)
    (by rw [finrank_map_conjugate, hY3])
  have hsupp : subspaceSupport d'.a (LinearMap.range V.mulVecLin) = S₂ := by
    rw [hV, subspaceSupport_swapped d d' hd' Y]
  have hVs : ∀ x, zornNorm (V.mulVec x) = 0 := by
    intro x
    have hmem : V.mulVec x ∈ Y.map zornConjugateLinear := by
      rw [← hV]
      exact ⟨x, rfl⟩
    exact totallySingular_map_conjugate hYs _ hmem
  have hrank : 11 ≤ tensorRank (restrictTensor zornTensor V) :=
    zorn_singular_three_restriction_lower V hVs (by rw [hV, finrank_map_conjugate, hY3])
  let O₀ : Submodule F (Vec 8 F) :=
    LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin 8 => F) 0)
  have hsecond : ∀ t ∈ S₂, d.c t 7 = 0 := by
    intro t ht
    have := restricted_outputs_mem d' V O₀ (fun x y => by
      have hmem : V.mulVec x ∈ Y.map zornConjugateLinear := by
        rw [← hV]
        exact ⟨x, rfl⟩
      obtain ⟨_, ⟨p, -, rfl⟩, hp⟩ := hmem
      change zorn (V.mulVec x) y 0 = 0
      rw [← hp]
      simp [zornConjugateLinear, zornConjugate, singularFourScalarInput, zorn])
      (by rw [hsupp]; omega) t (by rw [hsupp]; exact ht)
    change d'.c t 0 = 0 at this
    rw [hdc'] at this
    simpa [zornConjugate] using this
  -- every output factor lies in `O`, contradicting conciseness
  have hc7 : ∀ t, d.c t 7 = 0 := by
    intro t
    by_cases ht : t ∈ SingularFourLocal.active d
    · exact hloc t ht
    · exact hsecond t (hall_out t ht)
  have he := congrFun (d.eval_eq (Pi.single 7 1) (Pi.single 7 1)) 7
  rw [eval_zornTensor] at he
  simp only [hc7, mul_zero, Finset.sum_const_zero] at he
  simp [zorn] at he

/-- **Main theorem.** In a length-eighteen decomposition of the Zorn tensor over an
algebraically closed field of characteristic two, no totally singular four-dimensional input
space has exactly thirteen active labels. -/
theorem zorn_no_thirteen_label_singular_four [CharP F 2] [IsAlgClosed F] :
    ZornNoThirteenLabelSingularFour F := by
  intro d W hW4 hWs h13
  obtain ⟨d', hd'⟩ := exists_decomposition_standard_singular_four d W hW4 hWs
  exact zorn_standard_singular_four_not_thirteen d' (by rw [hd']; exact h13)

/-! ### Other modes and the five-label corollary -/

/-- Third-mode activity, measured by the octonion polar pairing of output factors with a
subspace of output vectors. -/
noncomputable def polarOutputSupport (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) : Finset (Fin r) :=
  subspaceSupport (fun t => polarDualCoordinates (d.c t)) W

theorem mem_polarOutputSupport (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (t : Fin r) :
    t ∈ polarOutputSupport d W ↔ ∃ w ∈ W, zornPolar (d.c t) w ≠ 0 := by
  rw [polarOutputSupport, mem_subspaceSupport]
  simp only [← zornPolar_eq_dot_polarDual]

/-- Moving the output factors to the first mode by two trilinear permutations. -/
theorem exists_output_decomposition (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      ∀ t x, dot (d'.a t) x = zornPolar (d.c t) (zornConjugate x) := by
  refine ⟨((d.toZornTrilinear.swapSecondThird).swapFirstSecond).toCoordinate, fun t x => ?_⟩
  change dot (polarDualCoordinates (zornConjugate (d.c t))) x = _
  rw [dot_polarDualCoordinates, polarDualCoordinates_involutive, zornPolar_move_conjugate]

theorem subspaceSupport_output (d d' : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hd' : ∀ t x, dot (d'.a t) x = zornPolar (d.c t) (zornConjugate x))
    (W : Submodule F (Vec 8 F)) :
    subspaceSupport d'.a (W.map zornConjugateLinear) = polarOutputSupport d W := by
  ext t
  rw [mem_subspaceSupport, mem_polarOutputSupport]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
    refine ⟨x, hx, ?_⟩
    change dot (d'.a t) (zornConjugate x) ≠ 0 at hne
    rwa [hd', zornConjugate_involutive] at hne
  · rintro ⟨x, hx, hne⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    change dot (d'.a t) (zornConjugate x) ≠ 0
    rwa [hd', zornConjugate_involutive]

/-- The thirteen-label exclusion for second inputs. -/
theorem zorn_no_thirteen_label_singular_four_second [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW4 : finrank F W = 4) (hWs : TotallySingular W) : (subspaceSupport d.b W).card ≠ 13 := by
  obtain ⟨d', hd', -⟩ := exists_swapped_decomposition d
  rw [← subspaceSupport_swapped d d' hd' W]
  exact zorn_no_thirteen_label_singular_four d' _ (by rw [finrank_map_conjugate, hW4])
    (totallySingular_map_conjugate hWs)

/-- The thirteen-label exclusion for output vectors under the polar pairing. -/
theorem zorn_no_thirteen_label_singular_four_output [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW4 : finrank F W = 4) (hWs : TotallySingular W) : (polarOutputSupport d W).card ≠ 13 := by
  obtain ⟨d', hd'⟩ := exists_output_decomposition d
  rw [← subspaceSupport_output d d' hd' W]
  exact zorn_no_thirteen_label_singular_four d' _ (by rw [finrank_map_conjugate, hW4])
    (totallySingular_map_conjugate hWs)

theorem zorn_singular_four_second_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW4 : finrank F W = 4) (hWs : TotallySingular W) : 13 ≤ (subspaceSupport d.b W).card := by
  obtain ⟨d', hd', -⟩ := exists_swapped_decomposition d
  rw [← subspaceSupport_swapped d d' hd' W]
  exact zorn_singular_four_subspace_support_lower d' _ (by rw [finrank_map_conjugate, hW4])
    (totallySingular_map_conjugate hWs)

theorem zorn_singular_four_output_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW4 : finrank F W = 4) (hWs : TotallySingular W) : 13 ≤ (polarOutputSupport d W).card := by
  obtain ⟨d', hd'⟩ := exists_output_decomposition d
  rw [← subspaceSupport_output d d' hd' W]
  exact zorn_singular_four_subspace_support_lower d' _ (by rw [finrank_map_conjugate, hW4])
    (totallySingular_map_conjugate hWs)

theorem zornLeft_ker_finrank_null {x : Vec 8 F} (hx : x ≠ 0) (hn : zornNorm x = 0) :
    finrank F (LinearMap.ker (zornLeft x)) = 4 := by
  have h := (zornLeft x).finrank_range_add_finrank_ker
  rw [zornLeft_four_at_null hx hn, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem zornLeft_ker_totallySingular {x : Vec 8 F} (hx : x ≠ 0) (hn : zornNorm x = 0) :
    TotallySingular (LinearMap.ker (zornLeft x)) := by
  intro y hy
  rw [zornLeft_ker_eq_range_conjugate hx hn] at hy
  obtain ⟨z, rfl⟩ := hy
  change zornNorm (zorn (zornConjugate x) z) = 0
  rw [zornNorm_mul, zornNorm_conjugate, hn, zero_mul]

/-- **Corollary.** No nonzero null first input has exactly five active labels. Its slice has
rank four, so the second or the output coefficients of the five labels span at most four
dimensions. Their annihilator is the corresponding totally singular multiplication kernel,
active on at most the thirteen other labels. -/
theorem zorn_no_null_input_five_active_labels [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {x : Vec 8 F} (hx : x ≠ 0)
    (hn : zornNorm x = 0) : (activeLabels d x).card ≠ 5 := by
  classical
  intro h5
  set S := activeLabels d x with hSdef
  have hrk := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hn, outputColumns_rank, inputRows_rank, ← hSdef, h5] at hrk
  have hcompl : (Finset.univ \ S).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h5]
  have hzero (y : Vec 8 F) (t : Fin 18) (ht : t ∉ S) : dot (d.a t) x = 0 := by
    by_contra hne
    exact ht ((mem_activeLabels d x t).mpr hne)
  by_cases hb : finrank F (labelSpan (F := F) d.b S) ≤ 4
  · have hK := labelKernel_finrank d.b S
    have hle : (labelKernel d.b S) ≤ LinearMap.ker (zornLeft x) := by
      intro y hy
      rw [mem_labelKernel] at hy
      change zorn x y = 0
      rw [← eval_zornTensor, d.eval_eq]
      funext o
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ S
      · rw [hy t ht]; ring
      · rw [hzero y t ht]; ring
    have hK4 : finrank F (labelKernel d.b S) = 4 := by
      have := Submodule.finrank_mono hle
      rw [zornLeft_ker_finrank_null hx hn] at this
      omega
    have hKs : TotallySingular (labelKernel d.b S) := fun y hy => zornLeft_ker_totallySingular hx hn y (hle hy)
    have hlow := zorn_singular_four_second_support_lower d (labelKernel d.b S) hK4 hKs
    have hne := zorn_no_thirteen_label_singular_four_second d (labelKernel d.b S) hK4 hKs
    have hup := Finset.card_le_card (subspaceSupport_labelKernel_subset d.b S)
    omega
  · have hc : finrank F (labelSpan (F := F) d.c S) ≤ 4 := by omega
    let pd : Vec 8 F →ₗ[F] Vec 8 F := {
      toFun := polarDualCoordinates
      map_add' := fun u v => by funext i; fin_cases i <;> simp [polarDualCoordinates, add_comm]
      map_smul' := fun s u => by funext i; fin_cases i <;> simp [polarDualCoordinates] }
    have hK := labelKernel_finrank (fun t => polarDualCoordinates (d.c t)) S
    have hspan : finrank F (labelSpan (F := F) (fun t => polarDualCoordinates (d.c t)) S) ≤ 4 := by
      have heq : labelSpan (F := F) (fun t => polarDualCoordinates (d.c t)) S =
          (labelSpan (F := F) d.c S).map pd := by
        rw [labelSpan, labelSpan, Submodule.map_span, ← Set.image_comp]
        rfl
      rw [heq]
      exact (Submodule.finrank_map_le _ _).trans hc
    have hxc : zornConjugate x ≠ 0 := by
      intro h
      apply hx
      have := congrArg zornConjugate h
      rw [zornConjugate_involutive] at this
      rw [this]
      funext i
      fin_cases i <;> simp [zornConjugate]
    have hnc : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, hn]
    have hle : (labelKernel (fun t => polarDualCoordinates (d.c t)) S) ≤ LinearMap.ker (zornLeft (zornConjugate x)) := by
      intro w hw
      rw [mem_labelKernel] at hw
      change zorn (zornConjugate x) w = 0
      apply zornPolarForm_nondegenerate.1
      intro y
      change zornPolar (zorn (zornConjugate x) w) y = 0
      rw [zornPolar_symm, ← zorn_polar_adjoint, ← eval_zornTensor, d.eval_eq]
      have hsum : (fun o => ∑ t, dot (d.a t) x * dot (d.b t) y * d.c t o) =
          ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t := by
        funext o
        simp [Finset.sum_apply]
      rw [hsum, zornPolar_sum]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ S
      · have := hw t ht
        rw [← zornPolar_eq_dot_polarDual] at this
        rw [this, mul_zero]
      · rw [hzero y t ht]; ring
    have hK4 : finrank F (labelKernel (fun t => polarDualCoordinates (d.c t)) S) = 4 := by
      have := Submodule.finrank_mono hle
      rw [zornLeft_ker_finrank_null hxc hnc] at this
      omega
    have hKs : TotallySingular (labelKernel (fun t => polarDualCoordinates (d.c t)) S) := fun w hw => zornLeft_ker_totallySingular hxc hnc w (hle hw)
    have hlow := zorn_singular_four_output_support_lower d (labelKernel (fun t => polarDualCoordinates (d.c t)) S) hK4 hKs
    have hne := zorn_no_thirteen_label_singular_four_output d (labelKernel (fun t => polarDualCoordinates (d.c t)) S) hK4 hKs
    have hup := Finset.card_le_card
      (subspaceSupport_labelKernel_subset (fun t => polarDualCoordinates (d.c t)) S)
    rw [polarOutputSupport] at hlow hne
    omega

end OctonionRank
