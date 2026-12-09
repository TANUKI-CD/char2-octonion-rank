import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OctonionRank

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem span_dual_eq_top_of_separates {ι : Type*} (a : ι → Dual F V)
    (h : ∀ x ≠ 0, ∃ i, a i x ≠ 0) :
    Submodule.span F (Set.range a) = ⊤ := by
  let W := Submodule.span F (Set.range a)
  have hZero : W.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨i, hi⟩ := h x hx0
    exact hi (((Submodule.mem_dualCoannihilator x).mp hx) (a i)
      (Submodule.subset_span ⟨i, rfl⟩))
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hZero, Submodule.dualAnnihilator_bot]

/-- Select actual evaluations from a separating family. Their values form
a coordinate isomorphism on the vector space. -/
theorem exists_selected_evaluation_equiv {ι : Type*} [Finite ι] {d : ℕ}
    (a : ι → Dual F V) (hd : finrank F V = d)
    (h : ∀ x ≠ 0, ∃ i, a i x ≠ 0) :
    ∃ j : Fin d → ι, Function.Injective j ∧
      Function.Bijective (LinearMap.pi fun k => a (j k) : V →ₗ[F] (Fin d → F)) := by
  classical
  obtain ⟨κ, b, hb, hSpan, hLI⟩ := exists_linearIndependent' F a
  let : Finite κ := Finite.of_injective b hb
  let : Fintype κ := Fintype.ofFinite κ
  have hTop := span_dual_eq_top_of_separates a h
  rw [hTop] at hSpan
  have hCard := finrank_span_eq_card hLI
  rw [hSpan, finrank_top, Subspace.dual_finrank_eq, hd] at hCard
  let e : κ ≃ Fin d := Fintype.equivFinOfCardEq hCard.symm
  let j := b ∘ e.symm
  let f : V →ₗ[F] (Fin d → F) := LinearMap.pi fun k => a (j k)
  have hspan : Submodule.span F (Set.range (a ∘ j)) = ⊤ := by
    convert hSpan using 2
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e.symm k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e k, by simp [j]⟩
  have hInj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine le_antisymm (fun x hx => ?_) bot_le
    have hz (k : Fin d) : a (j k) x = 0 := congrFun hx k
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨i, hi⟩ := h x hx0
    let ev : Dual F V →ₗ[F] F := {
      toFun := fun g => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hLe : Submodule.span F (Set.range (a ∘ j)) ≤ ev.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hz k
    exact hi (hLe (hspan.symm ▸ Submodule.mem_top))
  have hfd : finrank F V = finrank F (Fin d → F) := by simp [hd, Module.finrank_fintype_fun_eq_card]
  exact ⟨j, hb.comp e.symm.injective,
    ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd).1 hInj⟩⟩

omit [Module.Finite F V] in
/-- If the factors separate points on the first block, a graph over the
second block kills one actual label for each dimension of the first block. -/
theorem block_substitution_graph {P Q : Type*}
    [AddCommGroup P] [Module F P] [Module.Finite F P] [AddCommGroup Q] [Module F Q]
    {ι : Type*} [Fintype ι] {d : ℕ} (a : ι → Dual F V) (p : P →ₗ[F] V) (q : Q →ₗ[F] V)
    (hd : finrank F P = d) (hSep : ∀ x ≠ 0, ∃ i, a i (p x) ≠ 0) :
    ∃ S : Finset ι, S.card = d ∧ ∃ g : Q →ₗ[F] P,
      ∀ i ∈ S, ∀ y, a i (q y - p (g y)) = 0 := by
  classical
  obtain ⟨j, hj, hB⟩ := exists_selected_evaluation_equiv (fun i => (a i).comp p) hd hSep
  let E : P ≃ₗ[F] (Fin d → F) :=
    LinearEquiv.ofBijective (LinearMap.pi fun i => (a (j i)).comp p) hB
  let B : Q →ₗ[F] (Fin d → F) := LinearMap.pi fun i => (a (j i)).comp q
  let g := E.symm.toLinearMap.comp B
  let f : Fin d ↪ ι := ⟨j, hj⟩
  refine ⟨Finset.univ.map f, by simp, g, ?_⟩
  intro i hi y
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  change a (j k) (q y - p (g y)) = 0
  have h := congrFun (E.apply_symm_apply (B y)) k
  change a (j k) (p (g y)) = a (j k) (q y) at h
  rw [map_sub, h, sub_self]

end OctonionRank
