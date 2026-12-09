import OctonionRank.BorderRank.FixedSpaces
import OctonionRank.BorderRank.IncidenceAction

/-! The Zorn basis carries the vector and two half-spin weight systems of
type D₄. Dotting with (4096,256,16,1) and adding 10000 gives distinct
integer labels for the weight blocks needed below. -/
namespace OctonionRank.BorderApolarity
open Matrix BorderWeights

abbrev Root := Fin 4

def weight : Mode → Site → ℕ :=
  ![![18192,10512,10032,10002,9488,9968,9998,1808],
    ![6177,6143,5663,5633,13857,14337,14367,13823],
    ![5631,5665,6145,6175,14335,13855,13825,14369]]

def step : Root → ℕ := ![7680,480,30,34]

def rootMatrix (K : Type*) [Zero K] [One K] (r : Root) (a : Mode) : SiteMatrix K :=
  fun i j => if i = j ∨ weight a j + step r = weight a i then 1 else 0

private def entries : List TripleCoord :=
  [(0,0,0), (0,1,1), (0,2,2), (0,3,3), (1,2,6), (1,3,5), (1,4,0), (1,7,1),
   (2,1,6), (2,3,4), (2,5,0), (2,7,2), (3,1,5), (3,2,4), (3,6,0), (3,7,3),
   (4,0,4), (4,1,7), (4,5,3), (4,6,2), (5,0,5), (5,2,7), (5,4,3), (5,6,1),
   (6,0,6), (6,3,7), (6,4,2), (6,5,1), (7,4,4), (7,5,5), (7,6,6), (7,7,7)]

private def support : Finset TripleCoord := ⟨entries, by decide⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem binary_support : ∀ p : TripleCoord,
    tensorCoordinates (zornTensor : Tensor 8 8 8 (ZMod 2)) p = if p ∈ support then 1 else 0 :=
  by
    rintro ⟨i,j,k⟩
    exact (by decide : ∀ i j k : Site, tensorCoordinates (zornTensor : Tensor 8 8 8 (ZMod 2)) (i,j,k) = if (i,j,k) ∈ support then 1 else 0) i j k

private theorem support_weight : ∀ p ∈ support, tripleWeight weight p = 30000 := by
  rintro ⟨i,j,k⟩
  exact (by decide : ∀ i j k : Site, (i,j,k) ∈ support → tripleWeight weight (i,j,k) = 30000) i j k

private theorem support_coeff {K : Type*} [Field K] [CharP K 2] (p : TripleCoord) :
    tensorCoordinates (zornTensor : Tensor 8 8 8 K) p = if p ∈ support then 1 else 0 := by
  let f := ZMod.castHom (dvd_refl 2) K
  have he := congrArg f (binary_support p)
  simpa [tensorCoordinates, apply_ite f, map_zornTensor] using he

private theorem binary_square : ∀ (r : Root) (a : Mode) (i j : Site),
    (∑ k, rootMatrix (ZMod 2) r a i k * rootMatrix (ZMod 2) r a k j) =
      if i = j then 1 else 0 := by decide

private theorem map_rootMatrix {K : Type*} [Field K] [CharP K 2] (r : Root) (a : Mode) (i j : Site) :
    ZMod.castHom (dvd_refl 2) K (rootMatrix (ZMod 2) r a i j) = rootMatrix K r a i j := by
  unfold rootMatrix
  split <;> simp

private theorem root_square {K : Type*} [Field K] [CharP K 2] (r : Root) (a : Mode) :
    rootMatrix K r a * rootMatrix K r a = 1 := by
  ext i j
  have he := congrArg (ZMod.castHom (dvd_refl 2) K) (binary_square r a i j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, map_rootMatrix,
    apply_ite, map_one, map_zero] using he

private theorem sparse_invariance : ∀ (r : Root) (i j k : Site),
    (∑ q ∈ support, rootMatrix (ZMod 2) r 0 i q.1 *
      (rootMatrix (ZMod 2) r 1 j q.2.1 * rootMatrix (ZMod 2) r 2 k q.2.2)) =
      if (i,j,k) ∈ support then 1 else 0 := by
  intro r i
  fin_cases r <;> fin_cases i <;> decide

private theorem root_fixes {K : Type*} [Field K] [CharP K 2] (r : Root) :
    tripleAction (rootMatrix K r 0) (rootMatrix K r 1) (rootMatrix K r 2)
      (tensorCoordinates zornTensor) = tensorCoordinates zornTensor := by
  funext p
  rcases p with ⟨i,j,k⟩
  rw [tripleAction_apply, support_coeff (i,j,k)]
  rw [← Finset.sum_subset (Finset.subset_univ support) (fun q _ hq => by simp [support_coeff, hq])]
  have he := congrArg (ZMod.castHom (dvd_refl 2) K) (sparse_invariance r i j k)
  simp only [map_sum, map_mul, map_rootMatrix, apply_ite (ZMod.castHom (dvd_refl 2) K),
    map_one, map_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro q hq
  simp [support_coeff, hq]

theorem root_triangular {K : Type*} [Field K] (r : Root) (a : Mode) :
    Unitriangular (pairWeight weight a) (pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a))) := by
  intro x p hx
  rw [pairAction_apply, Finset.sum_eq_single p]
  · simp [rootMatrix]
  · intro q _ hn
    have hpos : 0 < step r := (by decide : ∀ t, 0 < step t) r
    by_cases h₁ : p.1 = q.1 ∨ weight a q.1 + step r = weight a p.1
    · by_cases h₂ : p.2 = q.2 ∨ weight (nextMode a) q.2 + step r = weight (nextMode a) p.2
      · have hlow : pairWeight weight a q < pairWeight weight a p := by
          unfold pairWeight
          rcases h₁ with e | e <;> rcases h₂ with f | f
          · exact (hn (Prod.ext e.symm f.symm)).elim
          · rw [e]; omega
          · rw [f]; omega
          · omega
        rw [hx q hlow, mul_zero]
      · simp [rootMatrix, h₂]
    · simp [rootMatrix, h₁]
  · simp

/-- A putative border-rank-fifteen presentation gives a triple of graded
pair spaces invariant under all four root transformations. -/
theorem zorn_fixed_spaces {F : Type*} [Field F] [CharP F 2]
    (h : BorderRankLE (zornTensor : Tensor 8 8 8 F) 15) :
    ∃ V : ValuationSubring (GenericField F), CharP (IsLocalRing.ResidueField V) 2 ∧
      ∃ E : Mode → PairSpace (IsLocalRing.ResidueField V),
      Incidence (tensorCoordinates zornTensor) E ∧
      (∀ a, Graded (pairWeight weight a) (E a)) ∧
      ∀ r a, (E a).map (pairAction (rootMatrix _ r a) (rootMatrix _ r (nextMode a))) = E a := by
  obtain ⟨V, φ, U, hU⟩ := incidence_of_borderRankLE h
  let K := IsLocalRing.ResidueField V
  let : CharP K 2 := charP_of_injective_ringHom φ.injective 2
  have H : Incidence (tensorCoordinates zornTensor) U := by
    change Incidence (fun p => (zornTensor : Tensor 8 8 8 K) p.1 p.2.1 p.2.2) U
    simpa only [tensorCoordinates, map_zornTensor] using hU
  refine ⟨V, ‹CharP K 2›, fixed_incidence weight 30000 ?_ _ (fun r a => root_triangular r a)
    (fun r _ hi => incidence_action _ (root_square r) (root_fixes r) hi) H⟩
  intro p hp
  apply support_weight
  by_contra hn
  exact hp (by simp [support_coeff, hn])

end OctonionRank.BorderApolarity
