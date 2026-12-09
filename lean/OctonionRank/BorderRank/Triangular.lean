import OctonionRank.BorderRank.InitialSpace

/-! For a graded space, an upper unitriangular transformation can only
decrease its intersections with the lower weight filtration. Equality at
every weight forces the transformation to preserve the space. -/
namespace OctonionRank.BorderWeights
open Module Submodule
variable {F I : Type*} [Field F] [Fintype I] (w : I → ℕ)

def truncation (d : ℕ) : (I → F) →ₗ[F] (I → F) where
  toFun x i := if w i < d then x i else 0
  map_add' _ _ := by ext i; by_cases h : w i < d <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : w i < d <;> simp [h]

theorem sum_layers (x : I → F) :
    ∑ d ∈ Finset.univ.image w, layer w d x = x := by
  ext i
  simp [Finset.sum_apply, layer, Finset.mem_image_of_mem w (Finset.mem_univ i)]

theorem truncate_graded {E : Submodule F (I → F)} (hE : Graded w E) {x : I → F} (hx : x ∈ E)
    (d : ℕ) : truncation w d x ∈ filtered w E d := by
  constructor
  · have he : truncation w d x =
        ∑ j ∈ (Finset.univ.image w).filter (· < d), layer w j x := by
      ext i
      simp [truncation, Finset.sum_apply, layer, Finset.mem_image_of_mem w (Finset.mem_univ i)]
    rw [he]
    exact sum_mem fun j _ => hE x hx j
  · intro i hi
    simp [truncation, Nat.not_lt_of_ge hi]

/-- At each weight the transformation equals the identity modulo contributions
from strictly lower source weights. -/
def Unitriangular (g : (I → F) →ₗ[F] (I → F)) : Prop :=
  ∀ (x : I → F) i, (∀ j, w j < w i → x j = 0) → g x i = x i

private theorem filter_map_le {g : (I → F) →ₗ[F] (I → F)} (hg : Unitriangular w g)
    {E : Submodule F (I → F)} (hE : Graded w E) (d : ℕ) :
    filtered w (E.map g) d ≤ (filtered w E d).map ((truncation w d).comp g) := by
  rintro _ ⟨⟨x, hx, rfl⟩, hlow⟩
  refine ⟨truncation w d x, truncate_graded w hE hx d, ?_⟩
  ext i
  by_cases hi : w i < d
  · have he := hg (x - truncation w d x) i (fun j hj => by
      simp [truncation, hj.trans hi])
    have hdiff : g x i - g (truncation w d x) i = 0 := by
      simpa [map_sub, truncation, hi] using he
    change (if w i < d then _ else 0) = _
    rw [ite_eq_left hi]
    exact (sub_eq_zero.mp hdiff).symm
  · change (if w i < d then _ else 0) = _
    rw [ite_eq_right hi, hlow i (Nat.le_of_not_lt hi)]

theorem finrank_filtered_map_le {g : (I → F) →ₗ[F] (I → F)} (hg : Unitriangular w g)
    {E : Submodule F (I → F)} (hE : Graded w E) (d : ℕ) :
    finrank F (filtered w (E.map g) d) ≤ finrank F (filtered w E d) :=
  (finrank_mono (filter_map_le w hg hE d)).trans (finrank_map_le ..)

noncomputable def score (E : Submodule F (I → F)) := ∑ i, finrank F (filtered w E (w i + 1))

theorem score_initial (E : Submodule F (I → F)) : score w (initial w E) = score w E :=
  Finset.sum_congr rfl fun _ _ => finrank_filtered_initial w E _

theorem score_map_le {g : (I → F) →ₗ[F] (I → F)} (hg : Unitriangular w g)
    {E : Submodule F (I → F)} (hE : Graded w E) : score w (E.map g) ≤ score w E :=
  Finset.sum_le_sum fun _ _ => finrank_filtered_map_le w hg hE _

theorem invariant_of_score_eq {g : (I → F) →ₗ[F] (I → F)} (hg : Unitriangular w g)
    {E : Submodule F (I → F)} (hE : Graded w E) (hs : score w (E.map g) = score w E) :
    E.map g = E := by
  have hall (i : I) : finrank F (filtered w (E.map g) (w i + 1)) =
      finrank F (filtered w E (w i + 1)) := by
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j (_ : j ∈ Finset.univ) => finrank_filtered_map_le w hg hE (w j + 1))).mp hs i (Finset.mem_univ _)
  have hinc : E ≤ E.map g := by
    intro x hx
    rw [← sum_layers w x]
    apply sum_mem
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    let n := w i + 1
    have hsub := filter_map_le w hg hE n
    have he := Submodule.eq_of_le_of_finrank_le hsub
      ((finrank_map_le ..).trans (hall i).ge)
    have hp : layer w (w i) x ∈ filtered w E n := ⟨hE x hx _, layer_below w x _⟩
    have hfix : truncation w n (g (layer w (w i) x)) = layer w (w i) x := by
      funext j
      by_cases hj : w j < n
      · have he' := hg (layer w (w i) x) j fun k hk => by
          have hki : w k ≠ w i := by dsimp [n] at hj; omega
          simp [layer, hki]
        simpa [truncation, hj] using he'
      · have hji : w j ≠ w i := by dsimp [n] at hj; omega
        simp [truncation, hj, layer, hji]
    exact (show layer w (w i) x ∈ filtered w (E.map g) n by
      rw [he]; exact ⟨_, hp, hfix⟩).1
  exact (Submodule.eq_of_le_of_finrank_le hinc (finrank_map_le ..)).symm

end OctonionRank.BorderWeights
