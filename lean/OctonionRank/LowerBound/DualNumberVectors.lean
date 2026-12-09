import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Submodule.Ker

namespace OctonionRank
namespace DualNumberVectors

open TrivSqZeroExt
open scoped DualNumber

variable {F : Type*} [Field F] {ι κ γ : Type*}

/-- The residue, `ε` coefficient, and two embeddings of coordinate vectors. -/
def residue (v : ι → F[ε]) : ι → F := fun i => (v i).fst
def tangent (v : ι → F[ε]) : ι → F := fun i => (v i).snd
def constant (v : ι → F) : ι → F[ε] := fun i => inl (v i)
def infinitesimal (v : ι → F) : ι → F[ε] := fun i => inr (v i)

@[simp] theorem residue_constant (v : ι → F) : residue (constant v) = v := rfl

@[simp] theorem residue_infinitesimal (v : ι → F) : residue (infinitesimal v) = 0 := rfl

@[simp] theorem residue_sub (u v : ι → F[ε]) : residue (u - v) = residue u - residue v := rfl

@[simp] theorem residue_add (u v : ι → F[ε]) : residue (u + v) = residue u + residue v := rfl

@[simp] theorem residue_zero : residue (0 : ι → F[ε]) = 0 := rfl

@[simp] theorem infinitesimal_zero : infinitesimal (0 : ι → F) = 0 := rfl

theorem infinitesimal_injective : Function.Injective (infinitesimal : (ι → F) → ι → F[ε]) := by
  intro u v h
  exact congrArg tangent h

theorem infinitesimal_tangent_eq {v : ι → F[ε]} (h : residue v = 0) :
    infinitesimal (tangent v) = v := by
  funext i
  apply TrivSqZeroExt.ext
  · exact (congrFun h i).symm
  · rfl

theorem eps_smul (v : ι → F[ε]) : (ε : F[ε]) • v = infinitesimal (residue v) := by
  funext i
  change (ε : F[ε]) * v i = inr (v i).fst
  apply TrivSqZeroExt.ext
  · simp only [fst_mul, DualNumber.fst_eps, zero_mul, fst_inr]
  · simp only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      zero_mul, one_mul, zero_add, snd_inr]

theorem map_infinitesimal (f : (ι → F[ε]) →ₗ[F[ε]] (κ → F[ε]))
    (f₀ : (ι → F) →ₗ[F] (κ → F))
    (hf : ∀ v, residue (f v) = f₀ (residue v)) (v : ι → F) :
    f (infinitesimal v) = infinitesimal (f₀ v) := by
  calc
    f (infinitesimal v) = f ((ε : F[ε]) • constant v) := by rw [eps_smul, residue_constant]
    _ = infinitesimal (f₀ v) := by rw [map_smul, eps_smul, hf, residue_constant]

/-- A complex of dual-number vector spaces that is exact after reduction is
exact before reduction. -/
theorem exact_lift (A : (ι → F[ε]) →ₗ[F[ε]] (κ → F[ε]))
    (B : (κ → F[ε]) →ₗ[F[ε]] (γ → F[ε]))
    (A₀ : (ι → F) →ₗ[F] (κ → F)) (B₀ : (κ → F) →ₗ[F] (γ → F))
    (hA : ∀ v, residue (A v) = A₀ (residue v))
    (hB : ∀ v, residue (B v) = B₀ (residue v))
    (hBA : ∀ v, B (A v) = 0) (hExact : B₀.ker ≤ A₀.range) :
    B.ker ≤ A.range := by
  intro v hv
  have hv' : B v = 0 := hv
  have hker : residue v ∈ B₀.ker := by
    change B₀ (residue v) = 0
    rw [← hB, hv', residue_zero]
  obtain ⟨u, hu⟩ := hExact hker
  have hrem : residue (v - A (constant u)) = 0 := by
    rw [residue_sub, hA, residue_constant, hu, sub_self]
  let w := tangent (v - A (constant u))
  have hw : infinitesimal w = v - A (constant u) := infinitesimal_tangent_eq hrem
  have hwker : w ∈ B₀.ker := by
    apply infinitesimal_injective
    rw [← map_infinitesimal B B₀ hB, hw, map_sub, hv', hBA, sub_self, infinitesimal_zero]
  obtain ⟨u', hu'⟩ := hExact hwker
  refine ⟨constant u + infinitesimal u', ?_⟩
  rw [map_add, map_infinitesimal A A₀ hA, hu', hw, add_sub_cancel]

/-- A cover of the lifted row kernel inside a prescribed range forces the
lifted pairings to vanish if the residue rows are surjective on that range
and annihilate the independent residue columns. -/
theorem columns_annihilated_in_range (A : (ι → F[ε]) →ₗ[F[ε]] (κ → F[ε]))
    (B : (κ → F[ε]) →ₗ[F[ε]] (γ → F[ε])) (Q : (κ → F[ε]) →ₗ[F[ε]] (κ → F[ε]))
    (A₀ : (ι → F) →ₗ[F] (κ → F)) (B₀ : (κ → F) →ₗ[F] (γ → F))
    (Q₀ : (κ → F) →ₗ[F] (κ → F))
    (hA : ∀ v, residue (A v) = A₀ (residue v))
    (hB : ∀ v, residue (B v) = B₀ (residue v))
    (hQ : ∀ v, residue (Q v) = Q₀ (residue v))
    (hAi : Function.Injective A₀) (hBs : Function.Surjective (B₀.comp Q₀))
    (hBA₀ : ∀ v, B₀ (A₀ v) = 0) (hAQ : A.range ≤ Q.range)
    (hCover : ∀ v ∈ Q.range, B v = 0 → v ∈ A.range)
    (u : ι → F[ε]) : B (A u) = 0 := by
  have hu : residue (B (A u)) = 0 := by rw [hB, hA, hBA₀]
  obtain ⟨w, hw⟩ := hBs (tangent (B (A u)))
  have hmem : A u - Q (infinitesimal w) ∈ Q.range :=
    Q.range.sub_mem (hAQ ⟨u, rfl⟩) ⟨_, rfl⟩
  have hker : B (A u - Q (infinitesimal w)) = 0 := by
    rw [map_sub, map_infinitesimal Q Q₀ hQ, map_infinitesimal B B₀ hB]
    change B (A u) - infinitesimal ((B₀.comp Q₀) w) = 0
    rw [hw, infinitesimal_tangent_eq hu, sub_self]
  obtain ⟨t, ht⟩ := hCover _ hmem hker
  have hrt : residue t = residue u := by
    apply hAi
    rw [← hA t, ht, residue_sub, hQ, residue_infinitesimal, map_zero, sub_zero, hA]
  have hr : residue (u - t) = 0 := by rw [residue_sub, hrt, sub_self]
  have hzero : B (A (u - t)) = 0 := by
    rw [← infinitesimal_tangent_eq hr, map_infinitesimal A A₀ hA,
      map_infinitesimal B B₀ hB, hBA₀, infinitesimal_zero]
  rwa [map_sub, map_sub, ht, hker, sub_zero] at hzero

end DualNumberVectors
end OctonionRank
