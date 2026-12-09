import OctonionRank.BorderRank.GradedIncidence
import OctonionRank.BorderRank.Triangular

/-! An elementary fixed-space argument for triangular symmetries of a tensor.
Minimizing the sum of the dimensions of the filtered pair spaces and taking
highest-weight components produces a simultaneous fixed triple. -/
namespace OctonionRank.BorderApolarity
open BorderWeights

theorem fixed_incidence {K R : Type*} [Field K] {T : TripleCoord → K}
    (w : Mode → Site → ℕ) (D : ℕ) (hT : ∀ p, T p ≠ 0 → tripleWeight w p = D)
    (g : R → Mode → (PairCoord → K) →ₗ[K] (PairCoord → K))
    (hg : ∀ r a, Unitriangular (pairWeight w a) (g r a))
    (hmap : ∀ r (E : Mode → PairSpace K), Incidence T E → Incidence T (fun a => (E a).map (g r a)))
    {U : Mode → PairSpace K} (hU : Incidence T U) :
    ∃ E : Mode → PairSpace K, Incidence T E ∧ (∀ a, Graded (pairWeight w a) (E a)) ∧
      ∀ r a, (E a).map (g r a) = E a := by
  classical
  let total (E : Mode → PairSpace K) := ∑ a, score (pairWeight w a) (E a)
  let P (n : ℕ) := ∃ E : Mode → PairSpace K, Incidence T E ∧ total E = n
  have hex : ∃ n, P n := ⟨_, U, hU, rfl⟩
  obtain ⟨S, hS, hmin⟩ := Nat.find_spec hex
  let E (a : Mode) := initial (pairWeight w a) (S a)
  have hE : Incidence T E := initial_incidence hS w D hT
  have hgraded (a : Mode) : Graded (pairWeight w a) (E a) := initial_graded (pairWeight w a) (S a)
  have hscore : total E = total S := Finset.sum_congr rfl fun a _ => score_initial _ _
  refine ⟨E, hE, hgraded, fun r a => invariant_of_score_eq _ (hg r a) (hgraded a) ?_⟩
  have hle (i : Mode) := score_map_le _ (hg r i) (hgraded i)
  have hge := Nat.find_min' hex (show P (total (fun i => (E i).map (g r i))) from
    ⟨_, hmap r E hE, rfl⟩)
  rw [← hmin, ← hscore] at hge
  exact (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hle i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => hle i) hge) a (Finset.mem_univ a)

end OctonionRank.BorderApolarity
