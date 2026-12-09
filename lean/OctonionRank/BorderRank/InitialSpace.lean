import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Taking highest-weight components of a subspace preserves dimension and
the dimensions of all its filtered pieces. We use integer weights shifted
into the natural numbers. -/
namespace OctonionRank.BorderWeights
open Module Submodule
variable {F I : Type*} [Field F] (w : I → ℕ)

def layer (d : ℕ) : (I → F) →ₗ[F] (I → F) where
  toFun x i := if w i = d then x i else 0
  map_add' _ _ := by ext i; by_cases h : w i = d <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : w i = d <;> simp [h]

def below (d : ℕ) : Submodule F (I → F) where
  carrier := {x | ∀ i, d ≤ w i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]

def filtered (E : Submodule F (I → F)) (d : ℕ) := E ⊓ below w d

def leadingPiece (E : Submodule F (I → F)) (d : ℕ) :=
  (filtered w E (d+1)).map (layer w d)

def initial (E : Submodule F (I → F)) : Submodule F (I → F) where
  carrier := {x | ∀ d, layer w d x ∈ leadingPiece w E d}
  zero_mem' := by intro d; rw [map_zero]; exact zero_mem _
  add_mem' := by intro x y hx hy d; rw [map_add]; exact (leadingPiece w E d).add_mem (hx d) (hy d)
  smul_mem' := by intro c x hx d; rw [map_smul]; exact smul_mem _ c (hx d)

def Graded (E : Submodule F (I → F)) : Prop := ∀ x ∈ E, ∀ d, layer w d x ∈ E

theorem layer_layer (x : I → F) (i j : ℕ) :
    layer w i (layer w j x) = if i = j then layer w j x else 0 := by
  funext k
  by_cases h : i = j <;> by_cases hi : w k = i <;> by_cases hj : w k = j <;>
    simp_all [layer]

theorem layer_below (x : I → F) (d : ℕ) : layer w d x ∈ below w (d+1) := by
  intro i hi
  simp [layer, show w i ≠ d by omega]

theorem initial_graded (E : Submodule F (I → F)) : Graded w (initial w E) := by
  intro x hx d j
  rw [layer_layer]
  split
  · subst j; exact hx d
  · exact zero_mem _

theorem leadingPiece_initial (E : Submodule F (I → F)) (d : ℕ) :
    leadingPiece w (initial w E) d = leadingPiece w E d := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1 d
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨layer w d x, ⟨?_, layer_below w x d⟩, by simp [layer_layer]⟩
    intro j
    rw [layer_layer]
    split
    · subst j; exact ⟨x, hx, rfl⟩
    · exact zero_mem _

private theorem finrank_step [Fintype I] (E : Submodule F (I → F)) (d : ℕ) :
    finrank F (leadingPiece w E d) + finrank F (filtered w E d) =
      finrank F (filtered w E (d+1)) := by
  let U := filtered w E (d+1)
  let f := (layer w d).comp U.subtype
  have hle : filtered w E d ≤ U := fun _ hx =>
    ⟨hx.1, fun i hi => hx.2 i (by omega)⟩
  have he : LinearMap.ker f = (filtered w E d).comap U.subtype := by
    ext x
    change layer w d (x : I → F) = 0 ↔ (x : I → F) ∈ filtered w E d
    constructor
    · intro hz
      refine ⟨x.prop.1, fun i hi => ?_⟩
      rcases eq_or_lt_of_le hi with h | h
      · simpa [layer, h] using congrFun hz i
      · exact x.prop.2 i h
    · intro hx
      ext i
      by_cases h : w i = d
      · simp [layer, h, hx.2 i h.ge]
      · simp [layer, h]
  have hr : LinearMap.range f = leadingPiece w E d := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  rw [← hr, ← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, ← he]
  exact f.finrank_range_add_finrank_ker

theorem finrank_filtered_initial [Fintype I] (E : Submodule F (I → F)) (d : ℕ) :
    finrank F (filtered w (initial w E) d) = finrank F (filtered w E d) := by
  induction d with
  | zero =>
    have hz : below (F := F) w 0 = ⊥ := by
      apply bot_unique
      exact fun x hx => funext fun i => hx i (Nat.zero_le _)
    unfold filtered
    rw [hz, inf_bot_eq, inf_bot_eq]
  | succ d ih =>
    rw [← finrank_step w _ d, ← finrank_step w E d, leadingPiece_initial, ih]

private theorem filtered_all [Fintype I] (E : Submodule F (I → F)) :
    filtered w E (Finset.univ.sup w + 1) = E := by
  refine inf_eq_left.mpr fun x _ i hi => ?_
  have h := Finset.le_sup (s := Finset.univ) (f := w) (Finset.mem_univ i)
  omega

theorem finrank_initial [Fintype I] (E : Submodule F (I → F)) :
    finrank F (initial w E) = finrank F E := by
  have h := finrank_filtered_initial w E (Finset.univ.sup w + 1)
  rwa [filtered_all, filtered_all] at h

end OctonionRank.BorderWeights
