import OctonionRank.LowerBound.ExteriorObstruction

/-! Exact decompositions of the four-dimensional exterior product. They arise from the nine
nonpivot labels of a thirteen-term restriction to a totally singular four-space. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A decomposition of the exterior product on `F⁴`: the six elementary alternators are the
output slices of the summands `a l ⊗ b l ⊗ z l`. -/
structure WedgeDecomposition (F : Type*) [Field F] (ι : Type*) [Fintype ι] where
  a : ι → Dual F (Vec 4 F)
  b : ι → Dual F (Vec 4 F)
  z : ι → AlternatingPair 4 → F
  slice : ∀ ij, elementaryAlternating ij = ∑ l, z l ij • bilinearProduct (a l) (b l)

/-- Two vectors are independent when no nontrivial combination vanishes. -/
theorem pair_independent_iff {x y : Vec 4 F} :
    LinearIndependent F ![x, y] ↔ ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0 :=
  LinearIndependent.pair_iff

/-- An independent pair is separated by a functional. -/
theorem exists_dual_separating {x y : Vec 4 F} (h : LinearIndependent F ![x, y]) :
    ∃ f : Dual F (Vec 4 F), f x = 1 ∧ f y = 0 := by
  have hx : x ∉ Submodule.span F {y} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := (pair_independent_iff.mp h) (-1) c (by rw [hc]; simp)
    exact one_ne_zero (neg_eq_zero.mp this.1)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hy : f y = 0 := by
    have : f y ∈ (Submodule.span F {y}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self y)
    rw [hmap] at this
    simpa using this
  refine ⟨(f x)⁻¹ • f, ?_, ?_⟩
  · simp [inv_mul_cancel₀ hf]
  · simp [hy]

/-- Two independent vectors are paired nontrivially by some alternating form. -/
theorem exists_alternating_ne_zero {x y : Vec 4 F} (h : LinearIndependent F ![x, y]) :
    ∃ Q : LinearMap.BilinForm F (Vec 4 F), (∀ v, Q v v = 0) ∧ Q x y ≠ 0 := by
  obtain ⟨f, hfx, hfy⟩ := exists_dual_separating h
  have h' : LinearIndependent F ![y, x] := by
    rw [pair_independent_iff] at h ⊢
    intro s t hst
    have := h t s (by rw [add_comm]; exact hst)
    exact ⟨this.2, this.1⟩
  obtain ⟨g, hgy, hgx⟩ := exists_dual_separating h'
  refine ⟨bilinearProduct f g - bilinearProduct g f, ?_, ?_⟩
  · intro v
    change f v * g v - g v * f v = 0
    ring
  · change f x * g y - g x * f y ≠ 0
    simp [hfx, hgy, hgx, hfy]

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

theorem elementary_mem_productSpan (ij : AlternatingPair 4) :
    elementaryAlternating ij ∈ productSpan E.a E.b := by
  rw [E.slice ij]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem alternating_mem (Q : LinearMap.BilinForm F (Vec 4 F)) (hQ : ∀ x, Q x x = 0) :
    Q ∈ productSpan E.a E.b :=
  alternating_mem_of_elementary _ E.elementary_mem_productSpan Q hQ

/-- A linear condition satisfied by every summand dyad holds on every alternating form. -/
theorem functional_alternating_eq_zero (Λ : LinearMap.BilinForm F (Vec 4 F) →ₗ[F] F)
    (hΛ : ∀ l, Λ (bilinearProduct (E.a l) (E.b l)) = 0)
    (Q : LinearMap.BilinForm F (Vec 4 F)) (hQ : ∀ x, Q x x = 0) : Λ Q = 0 := by
  have hle : productSpan E.a E.b ≤ LinearMap.ker Λ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hΛ l
  exact hle (E.alternating_mem Q hQ)

/-- No pair of independent vectors annihilates every summand dyad. -/
theorem not_all_dyads_vanish {x y : Vec 4 F} (hxy : LinearIndependent F ![x, y])
    (h : ∀ l, E.a l x * E.b l y = 0) : False := by
  obtain ⟨Q, hQ, hQxy⟩ := exists_alternating_ne_zero hxy
  exact hQxy (E.functional_alternating_eq_zero (bilinearEvaluation x y) h Q hQ)

/-- The transposed decomposition, with the two input families exchanged. -/
def transpose : WedgeDecomposition F ι where
  a := E.b
  b := E.a
  z l ij := -E.z l ij
  slice ij := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have h := congrArg (fun Q : LinearMap.BilinForm F (Vec 4 F) => Q y x) (E.slice ij)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, bilinearProduct_apply,
      smul_eq_mul] at h ⊢
    have hs := alternating_form_skew (elementaryAlternating ij) (elementaryAlternating_isAlt ij) x y
    rw [hs, h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring

@[simp] theorem transpose_a : E.transpose.a = E.b := rfl
@[simp] theorem transpose_b : E.transpose.b = E.a := rfl

/-- In a decomposition of length nine every factor is nonzero. -/
theorem factors_ne_zero (hc : Fintype.card ι = 9) (l : ι) : E.a l ≠ 0 ∧ E.b l ≠ 0 := by
  classical
  let S := {k : ι // E.a k ≠ 0 ∧ E.b k ≠ 0}
  have hSpan (ij : AlternatingPair 4) :
      elementaryAlternating ij ∈ productSpan (fun k : S => E.a k.1) (fun k : S => E.b k.1) := by
    rw [E.slice ij]
    have hsum : ∑ k, E.z k ij • bilinearProduct (E.a k) (E.b k) =
        ∑ k : S, E.z k.1 ij • bilinearProduct (E.a k.1) (E.b k.1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k => E.a k ≠ 0 ∧ E.b k ≠ 0)
        (fun k => E.z k ij • bilinearProduct (E.a k) (E.b k))]
      have h0 : ∑ k : {k // ¬ (E.a k ≠ 0 ∧ E.b k ≠ 0)},
          E.z k.1 ij • bilinearProduct (E.a k.1) (E.b k.1) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk := k.2
        simp only [not_and_or, not_not] at hk
        have : bilinearProduct (E.a k.1) (E.b k.1) = 0 := by
          rcases hk with hk | hk <;> (rw [hk]; ext x y; simp)
        rw [this, smul_zero]
      rw [h0, add_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h9 := exterior_four_length (fun k : S => E.a k.1) (fun k : S => E.b k.1)
    (fun k => k.2.1) (fun k => k.2.2) hSpan
  have hle : Fintype.card S ≤ Fintype.card ι := Fintype.card_subtype_le _
  by_contra hne
  have hlt : Fintype.card S < Fintype.card ι := by
    apply Fintype.card_subtype_lt (x := l)
    exact hne
  omega

theorem dyads_independent (hc : Fintype.card ι = 9) :
    LinearIndependent F (fun l => bilinearProduct (E.a l) (E.b l)) :=
  (exterior_four_length_nine_dimensions E.a E.b (fun l => (E.factors_ne_zero hc l).1)
    (fun l => (E.factors_ne_zero hc l).2) E.elementary_mem_productSpan hc).1

theorem diagonal_finrank (hc : Fintype.card ι = 9) :
    finrank F (diagonalProductSpan E.a E.b) = 3 :=
  (exterior_four_length_nine_dimensions E.a E.b (fun l => (E.factors_ne_zero hc l).1)
    (fun l => (E.factors_ne_zero hc l).2) E.elementary_mem_productSpan hc).2

open Classical in
/-- At most six first factors vanish at a nonzero vector, since the slice there has rank three. -/
theorem first_vanishing_card_le (hc : Fintype.card ι = 9) {x : Vec 4 F} (hx : x ≠ 0) :
    (Finset.univ.filter fun l => E.a l x = 0).card ≤ 6 := by
  classical
  by_contra hgt
  push Not at hgt
  let Z := Finset.univ.filter fun l => E.a l x ≠ 0
  have hZ : Z.card ≤ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l => E.a l x = 0)
    rw [Finset.card_univ, hc] at h
    change _ + Z.card = 9 at h
    omega
  let L : Vec 4 F →ₗ[F] (Z → F) := LinearMap.pi fun l => E.b l.1
  have hker : 2 ≤ finrank F (LinearMap.ker L) := by
    have h := L.finrank_range_add_finrank_ker
    have hr : finrank F (LinearMap.range L) ≤ 2 := by
      calc finrank F (LinearMap.range L) ≤ finrank F (Z → F) := Submodule.finrank_le _
        _ = Z.card := by simp
        _ ≤ 2 := hZ
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hnot : ¬ (LinearMap.ker L ≤ Submodule.span F {x}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx] at h1
    omega
  obtain ⟨y, hyk, hyx⟩ := Set.not_subset.mp hnot
  have hxy : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff' hx]
    intro c hc
    exact hyx (hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
  apply E.not_all_dyads_vanish hxy
  intro l
  by_cases hl : E.a l x = 0
  · rw [hl, zero_mul]
  · have hlZ : l ∈ Z := by simp [Z, hl]
    have hy : L y = 0 := hyk
    have hb : E.b l y = 0 := congrFun hy ⟨l, hlZ⟩
    rw [hb, mul_zero]

open Classical in
theorem second_vanishing_card_le (hc : Fintype.card ι = 9) {x : Vec 4 F} (hx : x ≠ 0) :
    (Finset.univ.filter fun l => E.b l x = 0).card ≤ 6 :=
  E.transpose.first_vanishing_card_le hc hx

/-- The value of a decomposition on a pair of inputs. -/
theorem slice_apply (ij : AlternatingPair 4) (x y : Vec 4 F) :
    elementaryAlternating ij x y = ∑ l, E.z l ij * (E.a l x * E.b l y) := by
  have h := congrArg (fun Q : LinearMap.BilinForm F (Vec 4 F) => Q x y) (E.slice ij)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, bilinearProduct_apply,
    smul_eq_mul] using h

/-- Exchange of one summand for a rank-one combination of first and output factors.
If `∑ d l • a l ⊗ z l = β ⊗ ζ` and `d i0 ≠ 0`, the summand `i0` is replaced by
`β ⊗ (d i0)⁻¹ b i0 ⊗ ζ`, and the other second factors absorb multiples of `b i0`. -/
noncomputable def exchange [DecidableEq ι] (d : ι → F) (β : Dual F (Vec 4 F))
    (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (i0 : ι) (hi0 : d i0 ≠ 0) :
    WedgeDecomposition F ι where
  a := Function.update E.a i0 β
  b l := if l = i0 then (d i0)⁻¹ • E.b i0 else E.b l - (d l / d i0) • E.b i0
  z := Function.update E.z i0 ζ
  slice ij := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, bilinearProduct_apply, smul_eq_mul]
    rw [E.slice_apply ij x y]
    have key (l : ι) :
        Function.update E.z i0 ζ l ij * (Function.update E.a i0 β l x *
          (if l = i0 then (d i0)⁻¹ • E.b i0 else E.b l - (d l / d i0) • E.b i0) y) =
        (E.z l ij * (E.a l x * E.b l y) - E.b i0 y / d i0 * (d l * E.a l x * E.z l ij)) +
          (if l = i0 then β x * ζ ij * (E.b i0 y / d i0) else 0) := by
      by_cases hl : l = i0
      · subst hl
        simp only [Function.update_self, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      · simp only [Function.update_of_ne hl, hl, ↓reduceIte, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hrel x ij, Finset.sum_ite_eq' Finset.univ i0]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring

theorem exchange_a [DecidableEq ι] (d : ι → F) (β : Dual F (Vec 4 F)) (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (i0 : ι) (hi0 : d i0 ≠ 0) :
    (E.exchange d β ζ hrel i0 hi0).a = Function.update E.a i0 β := rfl

theorem exchange_b_of_ne [DecidableEq ι] (d : ι → F) (β : Dual F (Vec 4 F))
    (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (i0 : ι) (hi0 : d i0 ≠ 0)
    {l : ι} (hl : l ≠ i0) :
    (E.exchange d β ζ hrel i0 hi0).b l = E.b l - (d l / d i0) • E.b i0 := by
  simp [exchange, hl]

theorem exchange_b_self [DecidableEq ι] (d : ι → F) (β : Dual F (Vec 4 F))
    (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (i0 : ι) (hi0 : d i0 ≠ 0) :
    (E.exchange d β ζ hrel i0 hi0).b i0 = (d i0)⁻¹ • E.b i0 := by
  simp [exchange]

theorem dyad_sum_apply (c : ι → F) (x y : Vec 4 F) :
    (∑ k, c k • bilinearProduct (E.a k) (E.b k)) x y = ∑ k, c k * (E.a k x * E.b k y) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, bilinearProduct_apply, smul_eq_mul]

/-- Coefficients of an alternating combination of the summand dyads are output evaluations. -/
theorem coefficient_eq_of_alternating (hc : Fintype.card ι = 9) (h : ι → F)
    (Q : LinearMap.BilinForm F (Vec 4 F))
    (hQdef : Q = ∑ k, h k • bilinearProduct (E.a k) (E.b k)) (hQ : ∀ x, Q x x = 0) (l : ι) :
    h l = ∑ ij : AlternatingPair 4, Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) * E.z l ij := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ι → F, g = fun k => ∑ ij : AlternatingPair 4,
      Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) * E.z k ij := ⟨_, rfl⟩
  have hQg (x y : Vec 4 F) : Q x y = ∑ k, g k * (E.a k x * E.b k y) := by
    have hsum := congrArg (fun R : LinearMap.BilinForm F (Vec 4 F) => R x y)
      (alternating_form_sum Q hQ)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hsum
    rw [hsum, hg]
    simp only [E.slice_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro ij _
    ring
  have hEq : ∑ k, h k • (fun l => bilinearProduct (E.a l) (E.b l)) k =
      ∑ k, g k • (fun l => bilinearProduct (E.a l) (E.b l)) k := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have h1 := congrArg (fun R : LinearMap.BilinForm F (Vec 4 F) => R x y) hQdef
    simp only [E.dyad_sum_apply] at h1
    rw [E.dyad_sum_apply, E.dyad_sum_apply, ← h1, hQg]
  have hli := E.dyads_independent hc
  rw [Fintype.linearIndependent_iffₛ] at hli
  rw [hli h g hEq l, hg]

/-- A rank-one combination `∑ d l • a l ⊗ z l = β ⊗ ζ` stays in the line of `β` after
weighting by any linear relation among the summand quadrics. -/
theorem rankOne_relation_weight (hc : Fintype.card ι = 9) (d : ι → F)
    (β : Dual F (Vec 4 F)) (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (h : ι → F)
    (hh : ∀ x, ∑ l, h l * (E.a l x * E.b l x) = 0) :
    ∃ c : F, ∀ x, ∑ l, d l * h l * E.a l x = c * β x := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : LinearMap.BilinForm F (Vec 4 F),
      Q = ∑ k, h k • bilinearProduct (E.a k) (E.b k) := ⟨_, rfl⟩
  have hQ : ∀ x, Q x x = 0 := by
    intro x
    rw [hQdef]
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hh x
  refine ⟨∑ ij : AlternatingPair 4, Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) * ζ ij, ?_⟩
  intro x
  have hcoef := E.coefficient_eq_of_alternating hc h Q hQdef hQ
  calc ∑ l, d l * h l * E.a l x
      = ∑ l, ∑ ij : AlternatingPair 4,
          Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) * (d l * E.a l x * E.z l ij) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hcoef l, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ij _
        ring
    _ = ∑ ij : AlternatingPair 4, Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) * (β x * ζ ij) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ij _
        rw [← Finset.mul_sum, hrel x ij]
    _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ij _
        ring

end WedgeDecomposition

end OctonionRank
