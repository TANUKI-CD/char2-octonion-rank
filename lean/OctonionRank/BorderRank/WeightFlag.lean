import OctonionRank.BorderRank.Triangular

/-! A graded invariant space outside a prescribed subspace has a vector of
one weight whose positive-degree root images lie in the prescribed space. -/
namespace OctonionRank.BorderWeights
open Submodule Module
variable {K I R : Type*} [Field K] [Fintype I] (w : I → ℕ)

def Pure (d : ℕ) (x : I → K) : Prop := ∀ i, w i ≠ d → x i = 0

omit [Fintype I] in
theorem pure_layer (d : ℕ) (x : I → K) : Pure w d (layer w d x) := by
  intro i hi; simp [layer, hi]

def Head (g : R → (I → K) →ₗ[K] (I → K)) (B : Submodule K (I → K)) (d : ℕ) (x : I → K) :=
  Pure w d x ∧ ∀ r, g r x - x ∈ B

theorem exists_head {g : R → (I → K) →ₗ[K] (I → K)} (hg : ∀ r, Unitriangular w (g r))
    {E B : Submodule K (I → K)} (hE : Graded w E) (hfix : ∀ r, E.map (g r) ≤ E)
    (hout : ¬ E ≤ B) :
    ∃ d ∈ Finset.univ.image w, ∃ x ∈ E, x ∉ B ∧ Head w g B d x := by
  classical
  let S := (Finset.univ.image w).filter (fun d => ∃ x ∈ E, x ∉ B ∧ Pure w d x)
  have hne : S.Nonempty := by
    by_contra! h
    apply hout
    intro x hx
    rw [← sum_layers w x]
    apply sum_mem
    intro d hd
    by_contra hn
    exact (Finset.notMem_empty d) (h ▸ (show d ∈ S from Finset.mem_filter.mpr
      ⟨hd, _, hE x hx d, hn, pure_layer w d x⟩))
  let d := S.max' hne
  have hd : d ∈ S := Finset.max'_mem _ _
  obtain ⟨hm, x, hx, hout', hpx⟩ := Finset.mem_filter.mp hd
  refine ⟨d, hm, x, hx, hout', hpx, fun r => ?_⟩
  let y := g r x - x
  have hy : y ∈ E := E.sub_mem (hfix r (mem_map_of_mem hx)) hx
  change y ∈ B
  rw [← sum_layers w y]
  apply sum_mem
  intro j hj
  by_cases hlow : j ≤ d
  · have hz : layer w j y = 0 := by
      funext i
      by_cases hi : w i = j
      · have he := hg r x i fun k hk => hpx k (by omega)
        simp [layer, hi, y, he]
      · simp [layer, hi]
    rw [hz]; exact zero_mem _
  · by_contra hn
    have hj' : j ∈ S := Finset.mem_filter.mpr ⟨hj, _, hE y hy j, hn, pure_layer w j y⟩
    exact hlow (Finset.le_max' _ _ hj')

end OctonionRank.BorderWeights
