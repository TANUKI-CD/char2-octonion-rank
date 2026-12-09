import OctonionRank.LowerBound.TwoQuadricsPolarRoot
import OctonionRank.LowerBound.CuspQuarticMain

/-! Side frames for the bridge from the decomposition to `CuspCore`.  For a side `s` of the
paired data with common factor `a`, the diagonal roots `γ` and the polar roots `ℓ` (relative to
a covector `χ` with `χ · a ≠ 0`) are linear forms on the square-root columns.  On covectors
annihilating `a`: `γ` is linear and injective, the polar roots are injective, and the split
identity `(γφ·r)(ℓψ·r)² = (γψ·r)(ℓφ·r)²` holds at every label. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem sq_sum_char_two [CharP F 2] (u : Vec 4 F) : (∑ i, u i) ^ 2 = ∑ i, u i ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [Fin.sum_univ_four]
  linear_combination (u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3) * h2

namespace RegularPairedData

variable (P : RegularPairedData F)

/-- A covector killing four square-root columns is zero. -/
theorem r_four [CharP F 2] [IsAlgClosed F] (c : Vec 4 F) (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, dot c (P.r t) = 0) : c = 0 := by
  have hc2 : (fun i => c i ^ 2) = 0 := by
    by_contra hne
    apply P.w_four hne S hS
    intro t ht
    have h := hz t ht
    have : dot (fun i => c i ^ 2) (P.w t) = dot c (P.r t) ^ 2 := by
      simp only [dot]
      rw [sq_sum_char_two]
      exact Finset.sum_congr rfl fun i _ => by rw [← P.r_sq t i]; ring
    rw [this, h]; ring
  funext i
  have := congrFun hc2 i
  simpa using this

end RegularPairedData

/-- Dual vectors to two independent covectors. -/
theorem exists_dual_pair {φ ψ : Vec 4 F} (h : PairIndependent φ ψ) :
    ∃ u u' : Vec 4 F, dot u φ = 1 ∧ dot u ψ = 0 ∧ dot u' φ = 0 ∧ dot u' ψ = 1 := by
  obtain ⟨i, j, hd⟩ := h
  have hd' : ψ j * φ i - φ j * ψ i ≠ 0 := by rwa [mul_comm (ψ j)]
  have hd'' : φ i * ψ j - ψ i * φ j ≠ 0 := by rwa [mul_comm (ψ i)]
  refine ⟨(ψ j / (φ i * ψ j - φ j * ψ i)) • Pi.single i 1 -
      (ψ i / (φ i * ψ j - φ j * ψ i)) • Pi.single j 1,
    (φ i / (φ i * ψ j - φ j * ψ i)) • Pi.single j 1 -
      (φ j / (φ i * ψ j - φ j * ψ i)) • Pi.single i 1, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, sub_mul,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    try ring

/-- The data of a side frame. -/
structure SideFrame [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) (s : RegularSide F) (a : Vec 4 F) where
  γ : Vec 4 F → Vec 4 F
  ℓ : Vec 4 F → Vec 4 F
  χ : Vec 4 F
  hχ : dot χ a ≠ 0
  hγ : ∀ φ ψ : Vec 4 F, dot φ a = 0 → dot ψ a = 0 → ∀ t,
    dot φ (s.x t) * dot ψ (s.y t) = dot (γ φ) (P.r t) * dot (γ ψ) (P.r t)
  hℓ : ∀ φ t, dot χ (s.x t) * dot φ (s.y t) + dot φ (s.x t) * dot χ (s.y t) =
    dot (ℓ φ) (P.r t) ^ 2

theorem exists_sideFrame [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) (s : RegularSide F)
    (hα : s.α = P.α) {a : Vec 4 F} (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}) :
    Nonempty (SideFrame P s a) := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
  obtain ⟨γ, ℓ, hγ, hℓ⟩ := side_roots P s hα ha hcf (Pi.single i₀ 1)
  exact ⟨⟨γ, ℓ, Pi.single i₀ 1, by rwa [dot_single_left'], hγ, hℓ⟩⟩

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

omit [CharP F 2] [IsAlgClosed F] in
theorem dot_add_smul (u v z : Vec 4 F) (c d : F) :
    dot (c • u + d • v) z = c * dot u z + d * dot v z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `γ` is linear on covectors annihilating `a`. -/
theorem γ_lin {φ ψ : Vec 4 F} (hφ : dot φ a = 0) (hψ : dot ψ a = 0) (c d : F) :
    Q.γ (c • φ + d • ψ) = c • Q.γ φ + d • Q.γ ψ := by
  classical
  have hcomb : dot (c • φ + d • ψ) a = 0 := by rw [dot_add_smul, hφ, hψ]; ring
  have key : ∀ t, dot (Q.γ (c • φ + d • ψ) - (c • Q.γ φ + d • Q.γ ψ)) (P.r t) = 0 := by
    intro t
    have e1 := Q.hγ _ _ hcomb hcomb t
    have e2 := Q.hγ _ _ hφ hφ t
    have e3 := Q.hγ _ _ hψ hψ t
    have e4 := Q.hγ _ _ hφ hψ t
    have e5 := Q.hγ _ _ hψ hφ t
    rw [dot_add_smul, dot_add_smul] at e1
    have hsub : dot (Q.γ (c • φ + d • ψ) - (c • Q.γ φ + d • Q.γ ψ)) (P.r t) =
        dot (Q.γ (c • φ + d • ψ)) (P.r t) - (c * dot (Q.γ φ) (P.r t) +
          d * dot (Q.γ ψ) (P.r t)) := by
      rw [← dot_add_smul]; simp [dot, Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    apply eq_of_sq_eq_sq_char_two
    rw [show (0 : F) ^ 2 = 0 by ring]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -e1 + c ^ 2 * e2 + d ^ 2 * e3 + c * d * e4 + c * d * e5 +
      ((c * dot (Q.γ φ) (P.r t) + d * dot (Q.γ ψ) (P.r t)) ^ 2 -
        dot (Q.γ (c • φ + d • ψ)) (P.r t) * (c * dot (Q.γ φ) (P.r t) +
        d * dot (Q.γ ψ) (P.r t))) * h2
  have h := fun S hS => P.r_four _ S hS (fun t _ => key t)
  have := h (Finset.univ.filter fun t : Fin 10 => t.val < 4) (by decide)
  exact (sub_eq_zero.mp this)

end SideFrame

end OctonionRank
