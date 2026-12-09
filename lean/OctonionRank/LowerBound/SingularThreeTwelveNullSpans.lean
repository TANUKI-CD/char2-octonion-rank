import OctonionRank.LowerBound.SingularThreeTwelveCorollaries
import OctonionRank.LowerBound.SingularThreeTwelveNarrow
import OctonionRank.LowerBound.ThirteenSingularFourExclusion
import OctonionRank.LowerBound.EightLabelPencils

/-! Coefficient spans of null inputs with four or six active labels, in all three modes. A null
input with four active labels has its opposing kernel cut out exactly by those labels. A null
input with six active labels has both opposing families of rank at most five. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

theorem stt_eq_zero_of_not_active (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x : Vec 8 F}
    {t : Fin r} (ht : t ∉ activeLabels d x) : dot (d.a t) x = 0 := by
  by_contra h
  exact ht ((mem_activeLabels d x t).mpr h)

theorem stt_labelKernel_le_ker (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x : Vec 8 F) :
    labelKernel d.b (activeLabels d x) ≤ LinearMap.ker (zornLeft x) := by
  intro y hy
  rw [mem_labelKernel] at hy
  change zorn x y = 0
  rw [← eval_zornTensor, stt_eval_sum_smul _ d]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t ∈ activeLabels d x
  · rw [hy t ht, mul_zero, zero_smul]
  · rw [stt_eq_zero_of_not_active d ht, zero_mul, zero_smul]

/-- A null first input with four active labels: their second factors cut out its kernel. -/
theorem stt_null_four_active_labelKernel (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {x : Vec 8 F} (hx : x ≠ 0) (hn : zornNorm x = 0) (h4 : (activeLabels d x).card = 4) :
    labelKernel d.b (activeLabels d x) = LinearMap.ker (zornLeft x) := by
  apply Submodule.eq_of_le_of_finrank_le (stt_labelKernel_le_ker d x)
  have hK := labelKernel_finrank d.b (activeLabels d x)
  have hS := stt_finrank_labelSpan_le_card d.b (activeLabels d x)
  rw [zornLeft_ker_finrank_null hx hn]
  omega

/-- A null first input with six active labels has second factors of rank at least five. -/
theorem stt_null_six_active_second_rank_ge [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {x : Vec 8 F} (hx : x ≠ 0)
    (hn : zornNorm x = 0) (h6 : (activeLabels d x).card = 6) :
    5 ≤ finrank F (labelSpan (F := F) d.b (activeLabels d x)) := by
  by_contra hlt
  have hK := labelKernel_finrank d.b (activeLabels d x)
  have hEq : labelKernel d.b (activeLabels d x) = LinearMap.ker (zornLeft x) := by
    apply Submodule.eq_of_le_of_finrank_le (stt_labelKernel_le_ker d x)
    rw [zornLeft_ker_finrank_null hx hn]
    omega
  have hlow := zorn_singular_four_second_support_lower d (LinearMap.ker (zornLeft x))
    (zornLeft_ker_finrank_null hx hn) (zornLeft_ker_totallySingular hx hn)
  rw [← hEq] at hlow
  have hsub := Finset.card_le_card (subspaceSupport_labelKernel_subset d.b (activeLabels d x))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    h6] at hsub
  omega

/-- A null first input with six active labels has output factors of rank at least five. -/
theorem stt_null_six_active_output_rank_ge [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {x : Vec 8 F} (hx : x ≠ 0)
    (hn : zornNorm x = 0) (h6 : (activeLabels d x).card = 6) :
    5 ≤ finrank F (labelSpan (F := F) d.c (activeLabels d x)) := by
  let e := d.toZornTrilinear.swapSecondThird.toCoordinate
  have hAct : activeLabels e (zornConjugate x) = activeLabels d x :=
    (zorn_output_coordinate_supports d x 0).1
  have hx' : zornConjugate x ≠ 0 := zornConjugate_ne_zero hx
  have hn' : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, hn]
  have h := stt_null_six_active_second_rank_ge e hx' hn' (by rw [hAct]; exact h6)
  rw [hAct] at h
  have hb : finrank F (labelSpan (F := F) e.b (activeLabels d x)) =
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) :=
    finrank_labelSpan_unchanged_of_injective d.c _ polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive)
  omega

/-- A null first input with six active labels: both opposing families have rank at most five. -/
theorem stt_null_six_active_spans [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {x : Vec 8 F} (hx : x ≠ 0)
    (hn : zornNorm x = 0) (h6 : (activeLabels d x).card = 6) :
    finrank F (labelSpan (F := F) d.b (activeLabels d x)) ≤ 5 ∧
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) ≤ 5 := by
  have hrk := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hn, outputColumns_rank, inputRows_rank, h6] at hrk
  have hb := stt_null_six_active_second_rank_ge d hx hn h6
  have hc := stt_null_six_active_output_rank_ge d hx hn h6
  omega

/-! ### Second inputs -/

theorem stt_swap_b_dot (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (t : Fin r) (x : Vec 8 F) :
    dot ((d.toZornTrilinear.swapFirstSecond.toCoordinate).b t) (zornConjugate x) = dot (d.a t) x :=
  stt_dot_polar_conjugate_polar _ _

/-- A null second input with six active labels has first factors of rank at most five. -/
theorem stt_second_null_six_active_first_span [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {y : Vec 8 F} (hy : y ≠ 0)
    (hn : zornNorm y = 0) (h6 : (activeVectorLabels d.b y).card = 6) :
    finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y)) ≤ 5 := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hAct : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have h := (stt_null_six_active_spans e (zornConjugate_ne_zero hy)
    (by rw [zornNorm_conjugate, hn]) (by rw [hAct]; exact h6)).1
  rw [hAct] at h
  have hb : finrank F (labelSpan (F := F) e.b (activeVectorLabels d.b y)) =
      finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y)) :=
    finrank_labelSpan_unchanged_of_injective d.a _ stt_secondToFirstCoefficient
      stt_secondToFirstCoefficient_injective
  omega

/-- A null second input with four active labels: their first factors cut out its left kernel. -/
theorem stt_second_null_four_active_kernel
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {y : Vec 8 F} (hy : y ≠ 0)
    (hn : zornNorm y = 0) (h4 : (activeVectorLabels d.b y).card = 4) (x : Vec 8 F) :
    x ∈ labelKernel d.a (activeVectorLabels d.b y) ↔ zorn x y = 0 := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hAct : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have hK := stt_null_four_active_labelKernel e (zornConjugate_ne_zero hy)
    (by rw [zornNorm_conjugate, hn]) (by rw [hAct]; exact h4)
  rw [hAct] at hK
  have h1 : x ∈ labelKernel d.a (activeVectorLabels d.b y) ↔
      zornConjugate x ∈ labelKernel e.b (activeVectorLabels d.b y) := by
    simp only [mem_labelKernel]
    constructor
    · intro h t ht; rw [stt_swap_b_dot]; exact h t ht
    · intro h t ht; rw [← stt_swap_b_dot]; exact h t ht
  rw [h1, hK, LinearMap.mem_ker]
  change zorn (zornConjugate y) (zornConjugate x) = 0 ↔ _
  rw [← zorn_conjugate_product]
  constructor
  · intro h
    have := congrArg zornConjugate h
    rwa [zornConjugate_involutive, show zornConjugate (0 : Vec 8 F) = 0 by
      funext j; fin_cases j <;> simp [zornConjugate]] at this
  · intro h; rw [h]; funext j; fin_cases j <;> simp [zornConjugate]

/-- Activity of a nonzero null second input is at least four and not five. -/
theorem stt_second_null_activity [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {y : Vec 8 F} (hy : y ≠ 0)
    (hn : zornNorm y = 0) :
    4 ≤ (activeVectorLabels d.b y).card ∧ (activeVectorLabels d.b y).card ≠ 5 := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hAct : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero hy)
  have h5 := zorn_no_null_input_five_active_labels e (zornConjugate_ne_zero hy)
    (by rw [zornNorm_conjugate, hn])
  rw [hAct] at h4 h5
  exact ⟨h4, h5⟩

/-! ### Output covectors -/

/-- The cyclic change of modes moving output factors to the first mode. -/
theorem stt_cycle_b_dot (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (t : Fin r) (x : Vec 8 F) :
    dot ((d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).b t) x = dot (d.a t) x := by
  change dot (polarDualCoordinates (zornConjugate
    (zornConjugate (polarDualCoordinates (d.a t))))) x = _
  simp only [polarDualCoordinates_involutive, zornConjugate_involutive]

theorem stt_cycle_active (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (ζ : Vec 8 F) :
    activeLabels (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate)
      (zornConjugate (polarDualCoordinates ζ)) = activeVectorLabels d.c ζ :=
  (zorn_cycle_output_to_first_supports d 0 0 ζ).1

theorem stt_output_null (ζ : Vec 8 F) (hn : zornNorm ζ = 0) :
    zornNorm (zornConjugate (polarDualCoordinates ζ)) = 0 := by
  rw [zornNorm_conjugate, zornNorm_polarDualCoordinates, hn]

theorem stt_output_ne_zero {ζ : Vec 8 F} (hζ : ζ ≠ 0) : zornConjugate (polarDualCoordinates ζ) ≠ 0 := by
  apply zornConjugate_ne_zero
  intro h
  apply hζ
  have := congrArg polarDualCoordinates h
  rwa [polarDualCoordinates_involutive, show polarDualCoordinates (0 : Vec 8 F) = 0 by
    funext j; fin_cases j <;> simp [polarDualCoordinates]] at this

/-- First inputs killed by the labels active at an output covector annihilate its partner. -/
theorem stt_output_labelKernel_mul (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (ζ x : Vec 8 F)
    (hx : x ∈ labelKernel d.a (activeVectorLabels d.c ζ)) :
    zorn (zornConjugate (polarDualCoordinates ζ)) x = 0 := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  rw [← eval_zornTensor, stt_eval_sum_smul _ D]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t ∈ activeVectorLabels d.c ζ
  · rw [stt_cycle_b_dot, (mem_labelKernel _ _ _).mp hx t ht, mul_zero, zero_smul]
  · rw [← stt_cycle_active d ζ] at ht
    rw [stt_eq_zero_of_not_active D ht, zero_mul, zero_smul]

/-- A null output covector with four active labels: their first factors cut out the kernel of
left multiplication by the conjugated polar partner. -/
theorem stt_output_null_four_active_kernel
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {ζ : Vec 8 F} (hζ : ζ ≠ 0)
    (hn : zornNorm ζ = 0) (h4 : (activeVectorLabels d.c ζ).card = 4) (x : Vec 8 F) :
    x ∈ labelKernel d.a (activeVectorLabels d.c ζ) ↔
      zorn (zornConjugate (polarDualCoordinates ζ)) x = 0 := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hK := stt_null_four_active_labelKernel D (stt_output_ne_zero hζ) (stt_output_null ζ hn)
    (by rw [stt_cycle_active]; exact h4)
  rw [stt_cycle_active] at hK
  have h1 : x ∈ labelKernel d.a (activeVectorLabels d.c ζ) ↔
      x ∈ labelKernel D.b (activeVectorLabels d.c ζ) := by
    simp only [mem_labelKernel]
    exact forall₂_congr fun i _ => by rw [stt_cycle_b_dot d i x]
  rw [h1, hK, LinearMap.mem_ker]
  rfl

/-- Activity of a nonzero null output covector is at least four and not five. -/
theorem stt_output_null_activity [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) {ζ : Vec 8 F} (hζ : ζ ≠ 0)
    (hn : zornNorm ζ = 0) :
    4 ≤ (activeVectorLabels d.c ζ).card ∧ (activeVectorLabels d.c ζ).card ≠ 5 := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have h4 := zorn_nonzero_first_active_card_lower D (stt_output_ne_zero hζ)
  have h5 := zorn_no_null_input_five_active_labels D (stt_output_ne_zero hζ) (stt_output_null ζ hn)
  rw [stt_cycle_active] at h4 h5
  exact ⟨h4, h5⟩

end OctonionRank
