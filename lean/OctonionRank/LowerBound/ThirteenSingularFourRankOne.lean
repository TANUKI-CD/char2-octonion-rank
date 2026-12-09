import OctonionRank.LowerBound.ThirteenSingularFourCenter

/-! Rank-one combinations of the first and output factors of a nine-term wedge decomposition.
If `∑ d l • a l ⊗ z l` has rank at most one, then either `d` has at most one nonzero entry or
`d` is proportional to a fixed vector `t` determined by the decomposition: `t l` is the
coefficient of the common line `a` in `b l = s l • a l + t l • a`. The proof exchanges a summand
for the rank-one combination and compares the common lines of the two decompositions. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

/-- Vanishing of a form on the common kernel of the two factors of summand `i`. -/
def VanishesOn (i : ι) (φ : Dual F (Vec 4 F)) : Prop :=
  ∀ x, E.a i x = 0 → E.b i x = 0 → φ x = 0

theorem center_coefficients [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (a : Dual F (Vec 4 F)) (ha : a ≠ 0) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l)
    (l : ι) : ∃ s t : F, t ≠ 0 ∧ E.b l = s • E.a l + t • a := by
  obtain ⟨σ, τ, h⟩ := hcen l
  have hτ : τ ≠ 0 := by
    intro hτ
    rw [hτ, zero_smul, add_zero] at h
    have hσ : σ ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact ha h
    apply E.first_ne_smul_center hc a ha hcen l σ⁻¹
    rw [h, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  refine ⟨-σ / τ, τ⁻¹, inv_ne_zero hτ, ?_⟩
  rw [h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  rw [show -σ / τ = -(τ⁻¹ * σ) by ring, ← add_assoc, ← add_smul, neg_add_cancel, zero_smul,
    zero_add]

open Classical in
/-- At most two summands have factors vanishing on the common kernel of summand `i₀`. -/
theorem vanishing_card_le_two [CharP F 2] [IsAlgClosed F]
    (hc : Fintype.card ι = 9) (a : Dual F (Vec 4 F)) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l)
    (s t : ι → F) (hst : ∀ l, E.b l = s l • E.a l + t l • a) (i₀ : ι) :
    (Finset.univ.filter fun i => E.VanishesOn i₀ (E.a i)).card ≤ 2 := by
  classical
  have haV : E.VanishesOn i₀ a := by
    intro x h1 h2
    obtain ⟨σ, τ, h⟩ := hcen i₀
    rw [h]
    simp [h1, h2]
  have hpartner : ∀ i, i ≠ i₀ → E.VanishesOn i₀ (E.a i) →
      (∃ β : F, E.a i = β • E.b i₀) ∧ (∃ γ : F, E.b i = γ • E.a i₀) := by
    intro i hi hV
    refine E.same_plane_swapped hc hi hV (fun x h1 h2 => ?_)
    rw [hst i]
    simp [hV x h1 h2, haV x h1 h2]
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hr
  have key : ∀ i j, i ≠ i₀ → j ≠ i₀ → i ≠ j → E.VanishesOn i₀ (E.a i) →
      E.VanishesOn i₀ (E.a j) → False := by
    intro i j hi hj hij hVi hVj
    obtain ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := hpartner i hi hVi
    obtain ⟨⟨β', hβ'⟩, ⟨γ', hγ'⟩⟩ := hpartner j hj hVj
    have hβ0 : β ≠ 0 := by
      rintro rfl; rw [zero_smul] at hβ; exact (E.factors_ne_zero hc i).1 hβ
    have hγ0 : γ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hγ; exact (E.factors_ne_zero hc i).2 hγ
    apply E.dyad_ne_smul hc hij.symm (β' * γ' / (β * γ))
    rw [hβ, hγ, hβ', hγ']
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [bilinearProduct_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  by_cases h1 : p = i₀
  · subst h1
    exact key q r (Ne.symm hpq) (Ne.symm hpr) hqr hq hr
  · by_cases h2 : q = i₀
    · subst h2
      exact key p r h1 (Ne.symm hqr) hpr hp hr
    · exact key p q h1 h2 hpq hp hq

theorem vanishesOn_smul {i : ι} {φ : Dual F (Vec 4 F)} (h : E.VanishesOn i φ) (c : F) :
    E.VanishesOn i (c • φ) := by
  intro x h1 h2
  simp [h x h1 h2]

theorem center_vanishesOn (a : Dual F (Vec 4 F))
    (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l) (i : ι) : E.VanishesOn i a := by
  intro x h1 h2
  obtain ⟨σ, τ, h⟩ := hcen i
  rw [h]
  simp [h1, h2]

theorem second_vanishesOn_of_first (a : Dual F (Vec 4 F))
    (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l) (s t : ι → F)
    (hst : ∀ l, E.b l = s l • E.a l + t l • a) {i₀ i : ι} (h : E.VanishesOn i₀ (E.a i)) :
    E.VanishesOn i₀ (E.b i) := by
  intro x h1 h2
  rw [hst i]
  simp [h x h1 h2, E.center_vanishesOn a hcen i₀ x h1 h2]

/-- A summand cannot have factors vanishing on the common kernels of two summands whose
planes differ. -/
theorem not_vanishesOn_both [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (a : Dual F (Vec 4 F)) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l) (s t : ι → F)
    (hst : ∀ l, E.b l = s l • E.a l + t l • a) {i₀ i₀' i : ι}
    (h' : ¬ E.VanishesOn i₀ (E.a i₀')) (hi : E.VanishesOn i₀ (E.a i)) :
    ¬ E.VanishesOn i₀' (E.a i) := by
  intro hi'
  apply h'
  have hb0 : E.VanishesOn i₀ (E.b i₀) := fun x _ h2 => h2
  by_cases e0 : i = i₀
  · subst e0
    by_cases e1 : i = i₀'
    · subst e1
      exact hi
    · obtain ⟨-, ⟨γ, hγ⟩⟩ := E.same_plane_swapped hc e1 hi'
        (E.second_vanishesOn_of_first a hcen s t hst hi')
      have hγ0 : γ ≠ 0 := by
        rintro rfl; rw [zero_smul] at hγ; exact (E.factors_ne_zero hc i).2 hγ
      have : E.a i₀' = γ⁻¹ • E.b i := by rw [hγ, smul_smul, inv_mul_cancel₀ hγ0, one_smul]
      rw [this]
      exact E.vanishesOn_smul hb0 _
  · obtain ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := E.same_plane_swapped hc e0 hi
      (E.second_vanishesOn_of_first a hcen s t hst hi)
    by_cases e1 : i = i₀'
    · subst e1
      rw [hβ]
      exact E.vanishesOn_smul hb0 _
    · obtain ⟨-, ⟨γ', hγ'⟩⟩ := E.same_plane_swapped hc e1 hi'
        (E.second_vanishesOn_of_first a hcen s t hst hi')
      have hγ0 : γ' ≠ 0 := by
        rintro rfl; rw [zero_smul] at hγ'; exact (E.factors_ne_zero hc i).2 hγ'
      have : E.a i₀' = (γ'⁻¹ * γ) • E.a i₀ := by
        rw [← smul_smul, ← hγ, hγ', smul_smul, inv_mul_cancel₀ hγ0, one_smul]
      rw [this]
      exact E.vanishesOn_smul (fun x h1 _ => h1) _

/-- One exchange: a rank-one combination with two nonzero entries is proportional to `t` on
every summand whose first factor does not vanish on the common kernel of summand `i₀`. -/
theorem rankOne_step [CharP F 2] [IsAlgClosed F] [DecidableEq ι] (hc : Fintype.card ι = 9)
    (a : Dual F (Vec 4 F)) (ha : a ≠ 0) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l)
    (s t : ι → F) (hst : ∀ l, E.b l = s l • E.a l + t l • a) (ht : ∀ l, t l ≠ 0)
    (d : ι → F) (β : Dual F (Vec 4 F)) (ζ : AlternatingPair 4 → F)
    (hrel : ∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) (i₀ : ι) (hi₀ : d i₀ ≠ 0)
    (i₁ : ι) (hi₁ : i₁ ≠ i₀) (hd₁ : d i₁ ≠ 0) :
    ∃ lam : F, lam ≠ 0 ∧ ∀ i, ¬ E.VanishesOn i₀ (E.a i) → d i = lam * t i := by
  classical
  obtain ⟨a', ha'0, hcen'⟩ := (E.exchange d β ζ hrel i₀ hi₀).exists_center hc
  have hexp : ∀ l, l ≠ i₀ → ∃ μ ν : F, ∀ x, a' x = (μ + ν * s l) * E.a l x + ν * t l * a x -
      ν * (d l / d i₀) * E.b i₀ x := by
    intro l hl
    obtain ⟨μ, ν, h⟩ := hcen' l
    refine ⟨μ, ν, fun x => ?_⟩
    rw [h, E.exchange_a, Function.update_of_ne hl, E.exchange_b_of_ne _ _ _ _ _ _ hl]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hst l]
    ring
  have haV := E.center_vanishesOn a hcen i₀
  have ha'V : E.VanishesOn i₀ a' := by
    by_contra hnot
    simp only [VanishesOn, not_forall] at hnot
    obtain ⟨x₁, h1, h2, hx1⟩ := hnot
    obtain ⟨K, hK, hKa⟩ := exists_common_kernel ![E.a i₀, E.b i₀, a'] (d := 1) (by
      have hle := finrank_range_le_card (R := F) (b := ![E.a i₀, E.b i₀, a'])
      rw [Fintype.card_fin] at hle
      change finrank F (Submodule.span F (Set.range ![E.a i₀, E.b i₀, a'])) ≤ 3 at hle
      omega)
    obtain ⟨xs, hxsK, hxs0⟩ := exists_mem_ne_zero_of_finrank hK
    have hxa : E.a i₀ xs = 0 := by simpa using hKa xs hxsK 0
    have hxb : E.b i₀ xs = 0 := by simpa using hKa xs hxsK 1
    have hxa' : a' xs = 0 := by simpa using hKa xs hxsK 2
    apply E.seven_vanishing_impossible hc hxs0 (i₀ := i₀) (i₁ := i₀)
    intro l hl _
    obtain ⟨μ, ν, hμν⟩ := hexp l hl
    have e1 := hμν x₁
    have e2 := hμν xs
    rw [haV x₁ h1 h2, h2] at e1
    rw [haV xs hxa hxb, hxb, hxa'] at e2
    have hm : μ + ν * s l ≠ 0 := by
      intro h0
      rw [h0] at e1
      apply hx1
      linear_combination e1
    have : (μ + ν * s l) * E.a l xs = 0 := by linear_combination -e2
    exact (mul_eq_zero.mp this).resolve_left hm
  by_cases hka : ∃ κ : F, a' = κ • a
  · exfalso
    obtain ⟨κ, hκ⟩ := hka
    have hκ0 : κ ≠ 0 := by rintro rfl; rw [zero_smul] at hκ; exact ha'0 hκ
    have hVsupp : ∀ l, l ≠ i₀ → d l ≠ 0 → E.VanishesOn i₀ (E.a l) := by
      intro l hl hdl x h1 h2
      obtain ⟨μ, ν, hμν⟩ := hexp l hl
      by_cases hm : μ + ν * s l = 0
      · exfalso
        have hν : ν ≠ 0 := by
          rintro rfl
          apply ha
          refine LinearMap.ext fun y => ?_
          have := hμν y
          rw [hκ, hm] at this
          simp only [LinearMap.smul_apply, smul_eq_mul, zero_mul, zero_add, sub_zero] at this
          simpa [hκ0] using this
        have hc0 : ν * (d l / d i₀) ≠ 0 := mul_ne_zero hν (div_ne_zero hdl hi₀)
        apply E.second_ne_smul_center hc a ha hcen i₀ ((ν * t l - κ) / (ν * (d l / d i₀)))
        refine LinearMap.ext fun y => ?_
        have := hμν y
        rw [hκ, hm] at this
        simp only [LinearMap.smul_apply, smul_eq_mul, zero_mul, zero_add] at this ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hc0]
        linear_combination this
      · have := hμν x
        rw [hκ, LinearMap.smul_apply, haV x h1 h2, h2] at this
        have h0 : (μ + ν * s l) * E.a l x = 0 := by linear_combination -this
        exact (mul_eq_zero.mp h0).resolve_left hm
    have hswap : ∀ l, l ≠ i₀ → d l ≠ 0 →
        (∃ β' : F, E.a l = β' • E.b i₀) ∧ (∃ γ' : F, E.b l = γ' • E.a i₀) := fun l hl hdl =>
      E.same_plane_swapped hc hl (hVsupp l hl hdl)
        (E.second_vanishesOn_of_first a hcen s t hst (hVsupp l hl hdl))
    have huniq : ∀ l, l ≠ i₀ → d l ≠ 0 → l = i₁ := by
      intro l hl hdl
      by_contra hne
      obtain ⟨⟨β₁, hβ₁⟩, ⟨γ₁, hγ₁⟩⟩ := hswap i₁ hi₁ hd₁
      obtain ⟨⟨β₂, hβ₂⟩, ⟨γ₂, hγ₂⟩⟩ := hswap l hl hdl
      have hβ0 : β₁ ≠ 0 := by
        rintro rfl; rw [zero_smul] at hβ₁; exact (E.factors_ne_zero hc i₁).1 hβ₁
      have hγ0 : γ₁ ≠ 0 := by
        rintro rfl; rw [zero_smul] at hγ₁; exact (E.factors_ne_zero hc i₁).2 hγ₁
      apply E.dyad_ne_smul hc hne (β₂ * γ₂ / (β₁ * γ₁))
      rw [hβ₁, hγ₁, hβ₂, hγ₂]
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      simp only [bilinearProduct_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    have hred : ∀ (h : ι → F) x, ∑ l, d l * h l * E.a l x =
        d i₀ * h i₀ * E.a i₀ x + d i₁ * h i₁ * E.a i₁ x := by
      intro h x
      apply Finset.sum_eq_add i₀ i₁ hi₁.symm
      · intro l _ hl
        by_cases hdl : d l = 0
        · rw [hdl, zero_mul, zero_mul]
        · exact absurd (huniq l hl.1 hdl) hl.2
      · simp
      · simp
    obtain ⟨h, hh, hh0, hh1⟩ := E.exists_quadric_relation hc hi₁.symm 1 0
    obtain ⟨c₀, hc₀⟩ := E.rankOne_relation_weight hc d β ζ hrel h hh
    obtain ⟨h', hh', hh0', hh1'⟩ := E.exists_quadric_relation hc hi₁.symm 0 1
    obtain ⟨c₁, hc₁⟩ := E.rankOne_relation_weight hc d β ζ hrel h' hh'
    have e0 : ∀ x, d i₀ * E.a i₀ x = c₀ * β x := fun x => by
      have := hc₀ x
      rw [hred, hh0, hh1] at this
      linear_combination this
    have e1 : ∀ x, d i₁ * E.a i₁ x = c₁ * β x := fun x => by
      have := hc₁ x
      rw [hred, hh0', hh1'] at this
      linear_combination this
    have hc₀0 : c₀ ≠ 0 := by
      rintro rfl
      apply (E.factors_ne_zero hc i₀).1
      refine LinearMap.ext fun x => ?_
      have := e0 x
      rw [zero_mul] at this
      simpa [hi₀] using this
    obtain ⟨⟨β₁, hβ₁⟩, -⟩ := hswap i₁ hi₁ hd₁
    have hβ0 : β₁ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hβ₁; exact (E.factors_ne_zero hc i₁).1 hβ₁
    apply E.not_isSquare hc i₀
    refine ⟨c₁ * d i₀ / (c₀ * d i₁ * β₁), LinearMap.ext fun x => ?_⟩
    have ex0 := e0 x
    have ex1 := e1 x
    rw [hβ₁, LinearMap.smul_apply, smul_eq_mul] at ex1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hden : c₀ * d i₁ * β₁ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀0 hd₁) hβ0
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination c₀ * ex1 - c₁ * ex0
  · push Not at hka
    by_cases hex : ∃ i, ¬ E.VanishesOn i₀ (E.a i)
    · have hform : ∀ i, ¬ E.VanishesOn i₀ (E.a i) → ∃ ν : F, ∀ x,
          a' x = ν * t i * a x - ν * (d i / d i₀) * E.b i₀ x := by
        intro i hi
        have hne : i ≠ i₀ := by rintro rfl; exact hi (fun x h1 _ => h1)
        obtain ⟨μ, ν, hμν⟩ := hexp i hne
        simp only [VanishesOn, not_forall] at hi
        obtain ⟨x, h1, h2, hx⟩ := hi
        have := hμν x
        rw [ha'V x h1 h2, haV x h1 h2, h2] at this
        have hm : μ + ν * s i = 0 := by
          have h0 : (μ + ν * s i) * E.a i x = 0 := by linear_combination -this
          exact (mul_eq_zero.mp h0).resolve_right hx
        refine ⟨ν, fun y => ?_⟩
        rw [hμν y, hm]
        ring
      obtain ⟨i', hi'⟩ := hex
      obtain ⟨ν₀, hν₀⟩ := hform i' hi'
      have hind : LinearIndependent F ![a, E.b i₀] :=
        (LinearIndependent.pair_iff' ha).mpr fun c hc' =>
          E.second_ne_smul_center hc a ha hcen i₀ c hc'.symm
      have hρ : ν₀ * (d i' / d i₀) ≠ 0 := by
        intro h0
        apply hka (ν₀ * t i')
        refine LinearMap.ext fun y => ?_
        rw [hν₀ y, h0]
        simp
      have hσ : ν₀ * t i' ≠ 0 := by
        intro h0
        apply hρ
        have hν0 : ν₀ = 0 := (mul_eq_zero.mp h0).resolve_right (ht i')
        rw [hν0, zero_mul]
      refine ⟨d i₀ * ((ν₀ * (d i' / d i₀)) / (ν₀ * t i')), mul_ne_zero hi₀ (div_ne_zero hρ hσ),
        fun i hi => ?_⟩
      obtain ⟨ν, hν⟩ := hform i hi
      have hzero : (ν * t i - ν₀ * t i') • a + (-(ν * (d i / d i₀)) + ν₀ * (d i' / d i₀)) •
          E.b i₀ = 0 := by
        refine LinearMap.ext fun y => ?_
        have e1 := hν y
        have e2 := hν₀ y
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        linear_combination e2 - e1
      have hco := (LinearIndependent.pair_iff.mp hind) _ _ hzero
      have h1 : ν * t i = ν₀ * t i' := sub_eq_zero.mp hco.1
      have h2 : ν * (d i / d i₀) = ν₀ * (d i' / d i₀) := by linear_combination -hco.2
      have hν0 : ν ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h1
        exact hσ h1.symm
      rw [mul_div_assoc', mul_div_assoc', div_left_inj' hi₀] at h2
      have hν₀0 : ν₀ ≠ 0 := by
        rintro rfl
        exact hσ (zero_mul _)
      have ht' := ht i'
      have hsimp : d i₀ * (ν₀ * (d i' / d i₀) / (ν₀ * t i')) = d i' / t i' := by
        field_simp
      rw [hsimp, div_mul_eq_mul_div, eq_div_iff ht']
      have hprod : ν * (d i * t i' - d i' * t i) = 0 := by
        linear_combination t i' * h2 - d i' * h1
      linear_combination (mul_eq_zero.mp hprod).resolve_left hν0
    · push Not at hex
      exact ⟨1, one_ne_zero, fun i hi => absurd (hex i) hi⟩

/-- **Rank-one combinations.** For a nine-term wedge decomposition there is a fixed vector
`t` such that every coefficient vector `d` with `∑ d l • a l ⊗ z l` of rank at most one either
has at most one nonzero entry or is a multiple of `t`. -/
theorem rankOne_classification [CharP F 2] [IsAlgClosed F] [DecidableEq ι]
    (hc : Fintype.card ι = 9) :
    ∃ τ : ι → F, ∀ (d : ι → F) (β : Dual F (Vec 4 F)) (ζ : AlternatingPair 4 → F),
      (∀ x ij, ∑ l, d l * E.a l x * E.z l ij = β x * ζ ij) →
      (∀ i j, d i ≠ 0 → d j ≠ 0 → i = j) ∨ ∃ lam : F, ∀ i, d i = lam * τ i := by
  classical
  obtain ⟨a, ha, hcen⟩ := E.exists_center hc
  choose s t ht hst using E.center_coefficients hc a ha hcen
  refine ⟨t, fun d β ζ hrel => ?_⟩
  by_cases hsupp : ∀ i j, d i ≠ 0 → d j ≠ 0 → i = j
  · exact Or.inl hsupp
  right
  push Not at hsupp
  obtain ⟨i₀, i₁, hd0, hd1, hne⟩ := hsupp
  obtain ⟨lam, hlam, hlamd⟩ :=
    E.rankOne_step hc a ha hcen s t hst ht d β ζ hrel i₀ hd0 i₁ (Ne.symm hne) hd1
  have hcard1 := E.vanishing_card_le_two hc a hcen s t hst i₀
  obtain ⟨i₀', hi₀'⟩ : ∃ i, ¬ E.VanishesOn i₀ (E.a i) := by
    by_contra hall
    push Not at hall
    have : (Finset.univ.filter fun i => E.VanishesOn i₀ (E.a i)) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => hall i
    rw [this, Finset.card_univ, hc] at hcard1
    omega
  have hd0' : d i₀' ≠ 0 := by rw [hlamd i₀' hi₀']; exact mul_ne_zero hlam (ht i₀')
  have hne' : i₀ ≠ i₀' := by rintro rfl; exact hi₀' (fun x h1 _ => h1)
  obtain ⟨lam', hlam', hlamd'⟩ :=
    E.rankOne_step hc a ha hcen s t hst ht d β ζ hrel i₀' hd0' i₀ hne' hd0
  have hcard2 := E.vanishing_card_le_two hc a hcen s t hst i₀'
  obtain ⟨j, hj, hj'⟩ : ∃ j, ¬ E.VanishesOn i₀ (E.a j) ∧ ¬ E.VanishesOn i₀' (E.a j) := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ (Finset.univ.filter fun i => E.VanishesOn i₀ (E.a i)) ∪
        (Finset.univ.filter fun i => E.VanishesOn i₀' (E.a i)) := by
      intro i _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : E.VanishesOn i₀ (E.a i)
      · exact Or.inl h
      · exact Or.inr (hall i h)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, hc] at this
    omega
  have hll : lam = lam' := by
    have := hlamd j hj
    rw [hlamd' j hj'] at this
    exact (mul_right_cancel₀ (ht j) this).symm
  refine ⟨lam, fun i => ?_⟩
  by_cases hi : E.VanishesOn i₀ (E.a i)
  · rw [hlamd' i (E.not_vanishesOn_both hc a hcen s t hst hi₀' hi), hll]
  · exact hlamd i hi

end WedgeDecomposition

end OctonionRank
