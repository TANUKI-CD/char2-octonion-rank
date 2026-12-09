import OctonionRank.BorderRank.Specialization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A subspace of a finite coordinate space specializes over a valuation
ring without loss of dimension. We choose a vector normalized at a coordinate
of maximal valuation, then eliminate that coordinate in the subspace. -/
namespace OctonionRank
namespace BorderLimit
open IsLocalRing Module

variable {K I : Type*} [Field K] (V : ValuationSubring K)

def reduction (W : Submodule K (I → K)) : Submodule (ResidueField V) (I → ResidueField V) where
  carrier := {y | ∃ x : I → V, (fun i => (x i : K)) ∈ W ∧ (fun i => residue V (x i)) = y}
  zero_mem' := ⟨0, W.zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, W.add_mem hx hy, by ext; simp⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := residue_surjective a
    exact ⟨fun i => b * x i, W.smul_mem (b : K) hx, by ext; simp⟩

private theorem exists_pivot [Fintype I] {W : Submodule K (I → K)} (h : W ≠ ⊥) :
    ∃ (i : I) (w : I → V), (fun j => (w j : K)) ∈ W ∧ w i = 1 := by
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => V.valuation (x j))
    ⟨k, Finset.mem_univ _⟩
  have hn' : x i ≠ 0 := by
    intro he
    have hle := hi k (Finset.mem_univ _)
    rw [he, map_zero] at hle
    exact hk ((map_eq_zero V.valuation).mp (le_antisymm hle zero_le))
  let w (j : I) : V := ⟨x j / x i, V.mem_of_valuation_le_one _ (by
    rw [map_div₀, div_le_one₀ (V.valuation.pos_iff.2 hn')]
    exact hi _ (Finset.mem_univ _))⟩
  refine ⟨i, w, ?_, Subtype.ext (div_self hn')⟩
  have he : (fun j => (w j : K)) = (x i)⁻¹ • x := by
    funext j
    exact div_eq_inv_mul _ _
  exact he ▸ W.smul_mem (x i)⁻¹ hx

private def cut {F : Type*} [Field F] (W : Submodule F (I → F)) (i : I) :=
  W ⊓ LinearMap.ker (LinearMap.proj i)

private theorem finrank_cut {F : Type*} [Field F] [Fintype I] (W : Submodule F (I → F))
    (i : I) {w : I → F} (hw : w ∈ W) (hi : w i = 1) :
    finrank F (cut W i) + 1 = finrank F W := by
  let f : W →ₗ[F] F := (LinearMap.proj i).comp W.subtype
  have hf : f ≠ 0 := by
    intro he
    exact one_ne_zero (hi.symm.trans (LinearMap.congr_fun he ⟨w, hw⟩))
  have he : LinearMap.ker f = (cut W i).comap W.subtype := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  rw [← (Submodule.comapSubtypeEquivOfLe (show cut W i ≤ W from inf_le_left)).finrank_eq, ← he]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hf

private theorem reduction_cut {W : Submodule K (I → K)} {i : I} {w : I → V}
    (hw : (fun j => (w j : K)) ∈ W) (hi : w i = 1) :
    reduction V (cut W i) = cut (reduction V W) i := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    have hz : x i = 0 := Subtype.ext h0
    change residue V (x i) = 0
    simp [hz]
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    change residue V (x i) = 0 at h0
    refine ⟨fun j => x j - x i * w j, ⟨W.sub_mem hx (W.smul_mem (x i : K) hw), ?_⟩, ?_⟩
    · change ((x i - x i * w i : V) : K) = 0
      simp [hi]
    · funext j
      simp [h0]

/-- The dimension of the space of residues of integral vectors in a plane
equals the dimension of the original plane over the fraction field. -/
theorem finrank_reduction [Fintype I] (W : Submodule K (I → K)) :
    finrank (ResidueField V) (reduction V W) = finrank K W := by
  classical
  generalize hd : finrank K W = d
  induction d using Nat.strong_induction_on generalizing W with
  | h d ih =>
    by_cases hb : W = ⊥
    · subst W
      have he : reduction V (⊥ : Submodule K (I → K)) = ⊥ := by
        apply bot_unique
        rintro _ ⟨x, hx, rfl⟩
        change (fun i => (x i : K)) = 0 at hx
        exact funext fun i => by
          have hz : x i = 0 := Subtype.ext (congrFun hx i)
          simp [hz]
      rw [he, finrank_bot]
      simpa using hd
    · obtain ⟨i, w, hw, hi⟩ := exists_pivot V hb
      have h₁ := finrank_cut W i hw (show (w i : K) = 1 by simp [hi])
      have h₂ := finrank_cut (reduction V W) i (w := fun j => residue V (w j))
        ⟨w, hw, rfl⟩ (by simp [hi])
      rw [← reduction_cut V hw hi] at h₂
      rw [ih _ (by omega) (cut W i) rfl] at h₂
      omega

end BorderLimit
end OctonionRank
