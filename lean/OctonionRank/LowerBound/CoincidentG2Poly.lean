import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-! Univariate polynomial tools for the `G2` corner: root counting with multiplicities along a
labelled family of parameters, and the integrality of a polynomial quotient that is a root of a
monic quadratic with polynomial coefficients. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

/-- A polynomial whose root multiplicity at every value dominates the number of labels with that
parameter has degree at least the number of labels (vacuous for the zero polynomial, whose root
multiplicities vanish). -/
theorem g2_card_le_natDegree [DecidableEq F] {ι : Type*} {p : F[X]} (T : Finset ι) (τ : ι → F)
    (h : ∀ a, (T.filter (fun t => τ t = a)).card ≤ p.rootMultiplicity a) :
    T.card ≤ p.natDegree := by
  classical
  calc T.card = ∑ a ∈ T.image τ, (T.filter (fun t => τ t = a)).card :=
        Finset.card_eq_sum_card_image τ T
    _ ≤ ∑ a ∈ T.image τ, p.roots.count a :=
        Finset.sum_le_sum fun a _ => by rw [count_roots]; exact h a
    _ ≤ ∑ a ∈ T.image τ ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card p.roots :=
        Multiset.sum_count_eq_card fun a ha =>
          Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha)
    _ ≤ p.natDegree := card_roots' p

/-- A fiber of size at most two lies below the root multiplicity when the polynomial vanishes at
the parameter and is divisible by the square of the linear factor whenever the fiber has two
elements. -/
theorem g2_fiber_le_mult [DecidableEq F] {ι : Type*} {p : F[X]} (hp : p ≠ 0) (T : Finset ι) (τ : ι → F) (a : F)
    (h2 : (T.filter (fun t => τ t = a)).card ≤ 2)
    (hr : ∀ t ∈ T, τ t = a → p.IsRoot a)
    (hd : 2 ≤ (T.filter (fun t => τ t = a)).card → (X - C a) ^ 2 ∣ p) :
    (T.filter (fun t => τ t = a)).card ≤ p.rootMultiplicity a := by
  rcases Nat.lt_or_ge (T.filter (fun t => τ t = a)).card 2 with hlt | hge
  · rcases Nat.lt_or_ge (T.filter (fun t => τ t = a)).card 1 with h0 | h1
    · omega
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp h1
      rw [Finset.mem_filter] at ht
      have := (rootMultiplicity_pos hp).mpr (hr t ht.1 ht.2)
      omega
  · have := (le_rootMultiplicity_iff hp).mpr (hd hge)
    omega

/-- Integrality: if `N / D` is a root of `Z² + A Z + B` (polynomial coefficients), then `D` divides
`N` and the quotient is a root of the same quadratic. -/
theorem g2_poly_quotient [IsAlgClosed F] (A B : F[X]) :
    ∀ (n : ℕ) (N D : F[X]), D.natDegree = n → D ≠ 0 →
      N ^ 2 + A * N * D + B * D ^ 2 = 0 →
      ∃ k, N = D * k ∧ k ^ 2 + A * k + B = 0 := by
  intro n
  induction n with
  | zero =>
    intro N D hn hD h
    have hDc : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero hn
    have hc : D.coeff 0 ≠ 0 := by
      intro h0; apply hD; rw [hDc, h0, C_0]
    have hcc : C (D.coeff 0)⁻¹ * C (D.coeff 0) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    refine ⟨C (D.coeff 0)⁻¹ * N, ?_, ?_⟩
    · linear_combination (-(C (D.coeff 0)⁻¹ * N)) * hDc - N * hcc
    · have h' := h
      rw [hDc] at h'
      linear_combination C (D.coeff 0)⁻¹ ^ 2 * h' -
        (A * C (D.coeff 0)⁻¹ * N + B * (1 + C (D.coeff 0)⁻¹ * C (D.coeff 0))) * hcc
  | succ n ih =>
    intro N D hn hD h
    obtain ⟨e, he⟩ := IsAlgClosed.exists_root D (by
      rw [degree_eq_natDegree hD, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hD1 : (X - C e) * (D /ₘ (X - C e)) = D := mul_divByMonic_eq_iff_isRoot.mpr he
    have hN : IsRoot N e := by
      have h2 := congrArg (eval e) h
      have hDe : eval e D = 0 := he
      simp only [eval_add, eval_mul, eval_pow, hDe, mul_zero, add_zero, eval_zero,
        zero_pow two_ne_zero] at h2
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    have hN1 : (X - C e) * (N /ₘ (X - C e)) = N := mul_divByMonic_eq_iff_isRoot.mpr hN
    have hX : (X - C e : F[X]) ≠ 0 := X_sub_C_ne_zero e
    have h1 : (N /ₘ (X - C e)) ^ 2 + A * (N /ₘ (X - C e)) * (D /ₘ (X - C e)) +
        B * (D /ₘ (X - C e)) ^ 2 = 0 := by
      have h3 : (X - C e) ^ 2 * ((N /ₘ (X - C e)) ^ 2 + A * (N /ₘ (X - C e)) * (D /ₘ (X - C e)) +
          B * (D /ₘ (X - C e)) ^ 2) = 0 := by
        have h' := h
        rw [← hN1, ← hD1] at h'
        linear_combination h'
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h0) hX
      · exact h0
    have hD1ne : D /ₘ (X - C e) ≠ 0 := by
      intro h0; apply hD; rw [← hD1, h0, mul_zero]
    have hdeg : (D /ₘ (X - C e)).natDegree = n := by
      have := congrArg natDegree hD1
      rw [natDegree_mul hX hD1ne, natDegree_X_sub_C] at this
      omega
    obtain ⟨k, hk, hk2⟩ := ih _ _ hdeg hD1ne h1
    exact ⟨k, by rw [← hN1, ← hD1, hk, mul_assoc], hk2⟩

/-- A root of `Z² + A Z + B` with `deg A ≤ n` and `deg B ≤ 2n` has degree at most `n`. -/
theorem g2_natDegree_le_of_quad {n : ℕ} {k A B : F[X]} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ 2 * n) (h : k ^ 2 + A * k + B = 0) : k.natDegree ≤ n := by
  by_contra hlt
  push Not at hlt
  have e : k ^ 2 = -(A * k + B) := by linear_combination h
  have h1 : (k ^ 2).natDegree = 2 * k.natDegree := by rw [natDegree_pow]
  have h2 : (-(A * k + B)).natDegree ≤ max (n + k.natDegree) (2 * n) := by
    rw [natDegree_neg]
    refine (natDegree_add_le _ _).trans (max_le_max ?_ hB)
    exact natDegree_mul_le.trans (by omega)
  rw [← e, h1] at h2
  omega

end OctonionRank
