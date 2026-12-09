import OctonionRank.LowerBound.CoincidentG2Basis

/-! Two terminal arguments of the `G2` corner.  (Q) If the third plus polar root lies in the span
of `xA, xB, lA`, the plus diagonal roots satisfy a conic relation with a nonzero `xB x₃`
coefficient.  (B) The covectors `xA, xB, lA` are independent, since a relation among them puts
every label in one of at most two parameter fibers or in `ker xA`. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

/-- If a nonzero polynomial vanishes at the parameter of every label of `T` and every parameter
fiber has at most `n` labels, then `T` has at most `n · deg f` labels. -/
theorem g2_fiber_pow [DecidableEq F] {ι : Type*} {f : F[X]} (hf : f ≠ 0) (n : ℕ)
    (T : Finset ι) (τ : ι → F) (hroot : ∀ t ∈ T, f.IsRoot (τ t))
    (hfib : ∀ e, (T.filter (fun t => τ t = e)).card ≤ n) : T.card ≤ n * f.natDegree := by
  have h := g2_card_le_natDegree (p := f ^ n) T τ fun e => by
    rcases Nat.eq_zero_or_pos (T.filter (fun t => τ t = e)).card with h0 | hpos
    · omega
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at ht
      have hr : f.IsRoot e := ht.2 ▸ hroot t ht.1
      have := (le_rootMultiplicity_iff (pow_ne_zero n hf)).mpr
        (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hr) n)
      exact (hfib e).trans this
  rwa [natDegree_pow] at h

variable [CharP F 2]

/-- (Q) The third plus polar root does not lie in the span of `xA, xB, lA`. -/
theorem g2_conic_false (r : Fin 10 → Vec 4 F) (xA xB lA l3 x3 : Vec 4 F) (τ : Fin 10 → F)
    (lam : F) (hlam : lam ≠ 0)
    (hxB : ∀ t, dot xB (r t) = τ t ^ 2 * dot xA (r t))
    (hlA : ∀ t, dot lA (r t) = lam * τ t * dot xA (r t))
    (splitP : ∀ t, dot xA (r t) * dot l3 (r t) ^ 2 = dot x3 (r t) * dot lA (r t) ^ 2)
    (conicP : ∀ a b c d e f : F, (∀ t, a * dot xA (r t) ^ 2 + b * dot xB (r t) ^ 2 +
      c * dot x3 (r t) ^ 2 + d * (dot xA (r t) * dot xB (r t)) +
      e * (dot xA (r t) * dot x3 (r t)) + f * (dot xB (r t) * dot x3 (r t)) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)
    (c0 c1 c2 : F) (hl : l3 = c0 • xA + c1 • xB + c2 • lA) : False := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have key := conicP (c0 ^ 2) (c1 ^ 2) 0 (c2 ^ 2 * lam ^ 2) 0 (lam ^ 2) fun t => by
    have hs := splitP t
    rw [hl, g2_dot_comb3, hxB, hlA] at hs
    rw [hxB]
    set a := dot xA (r t)
    set s := τ t
    set x3 := dot x3 (r t)
    by_cases ha : a = 0
    · rw [ha]; ring
    · have : a * (c0 ^ 2 * a ^ 2 + c1 ^ 2 * (s ^ 2 * a) ^ 2 + 0 * x3 ^ 2 +
          c2 ^ 2 * lam ^ 2 * (a * (s ^ 2 * a)) + 0 * (a * x3) + lam ^ 2 * ((s ^ 2 * a) * x3)) = 0 := by
        linear_combination hs + (a ^ 2 * s * (-a * c0 * c1 * s - a * c0 * c2 * lam -
          a * c1 * c2 * lam * s ^ 2 + lam ^ 2 * s * x3)) * h2
      exact (mul_eq_zero.mp this).resolve_left ha
  exact hlam (pow_eq_zero_iff two_ne_zero |>.mp key.2.2.2.2.2)

omit [CharP F 2] in
/-- (B) A nontrivial relation among `xA, xB, lA` is impossible. -/
theorem g2_dependent_false (r : Fin 10 → Vec 4 F)
    (four : ∀ (c : Vec 4 F) (S : Finset (Fin 10)), S.card = 4 → (∀ t ∈ S, dot c (r t) = 0) → c = 0)
    (xA xB lA : Vec 4 F) (τ : Fin 10 → F) (lam : F) (hlam : lam ≠ 0)
    (hxB : ∀ t, dot xB (r t) = τ t ^ 2 * dot xA (r t))
    (hlA : ∀ t, dot lA (r t) = lam * τ t * dot xA (r t))
    (hxA : xA ≠ 0) (hsh : ∀ e : F, xB - e • xA ≠ 0)
    (g0 g1 g2 : F) (hg : g0 • xA + g1 • xB + g2 • lA = 0) (hne : g0 ≠ 0 ∨ g1 ≠ 0 ∨ g2 ≠ 0) :
    False := by
  classical
  have hf : (C g0 + C (g2 * lam) * X + C g1 * X ^ 2 : F[X]) ≠ 0 := by
    intro h
    obtain ⟨h0, h1, h2⟩ := g2_quad_eq_zero h
    have h1' : g2 = 0 := (mul_eq_zero.mp h1).resolve_right hlam
    rcases hne with h | h | h <;> contradiction
  set T := Finset.univ.filter (fun t : Fin 10 => dot xA (r t) ≠ 0)
  have hroot : ∀ t ∈ T, (C g0 + C (g2 * lam) * X + C g1 * X ^ 2 : F[X]).IsRoot (τ t) := by
    intro t ht
    have ha : dot xA (r t) ≠ 0 := (Finset.mem_filter.mp ht).2
    have h := congrArg (fun c => dot c (r t)) hg
    simp only [g2_dot_comb3, hxB, hlA] at h
    have h0 : dot (0 : Vec 4 F) (r t) = 0 := by simp [dot]
    rw [h0] at h
    have : dot xA (r t) * (g0 + g2 * lam * τ t + g1 * τ t ^ 2) = 0 := by linear_combination h
    have := (mul_eq_zero.mp this).resolve_left ha
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination this
  have hfib : ∀ e, (T.filter (fun t => τ t = e)).card ≤ 3 := by
    intro e
    by_contra hlt
    apply hsh (e ^ 2)
    refine g2_four_zero four _ (T.filter (fun t => τ t = e)) (by omega) fun t ht => ?_
    rw [Finset.mem_filter] at ht
    rw [g2_dot_sub_smul, hxB, ht.2]; ring
  have hT := g2_fiber_pow hf 3 T τ hroot hfib
  have hdeg : (C g0 + C (g2 * lam) * X + C g1 * X ^ 2 : F[X]).natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · rw [natDegree_C]; omega
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
  have hTc : (Finset.univ.filter (fun t : Fin 10 => ¬ dot xA (r t) ≠ 0)).card ≤ 3 := by
    by_contra hlt
    apply hxA
    refine g2_four_zero four _ (Finset.univ.filter (fun t : Fin 10 => ¬ dot xA (r t) ≠ 0))
      (by omega) fun t ht => ?_
    simpa using (Finset.mem_filter.mp ht).2
  have hsum : T.card + (Finset.univ.filter (fun t : Fin 10 => ¬ dot xA (r t) ≠ 0)).card = 10 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have : T.card ≤ 6 := hT.trans (by omega)
  omega

end OctonionRank
