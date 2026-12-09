import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Lean.Elab.Tactic.Omega

namespace OctonionRank

open Module

variable {F W V : Type*} [Field F]
variable [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem finrank_end_product_le_middle (A K B : End F V) :
    finrank F (A * K * B).range ≤ finrank F K.range := by
  rw [mul_assoc]
  change finrank F (A.comp (K.comp B)).range ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem finrank_end_sum_le_sum (A B : End F V) :
    finrank F (A+B).range ≤ finrank F A.range + finrank F B.range := by
  have h : (A+B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x,⟨x,rfl⟩,B x,⟨x,rfl⟩,rfl⟩
  have h' := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  have h'' := Submodule.finrank_mono h
  omega

omit [Module.Finite F V] in
theorem normalized_inverse_second_order_identity
    {A : Type*} [Ring A] [Algebra F A]
    (K R K₁ K₂ M₁ M₂ : A) (n : F)
    (h0 : R*K = 0) (h1 : R*K₁ + M₁*K = 0)
    (h2 : K*M₂ + K₁*M₁ + K₂*R = n • 1) :
    R*K₂*R - M₁*K*M₁ = n • R := by
  have h := congrArg (fun T : A => R*T) h2
  change R*(K*M₂ + K₁*M₁ + K₂*R) = R*(n • 1) at h
  have he : R*K₁ = -(M₁*K) := eq_neg_of_add_eq_zero_left h1
  rw [mul_add,mul_add,← mul_assoc R K M₂,← mul_assoc R K₁ M₁,← mul_assoc R K₂ R,
    h0,zero_mul,zero_add,he,neg_mul,mul_smul_comm,mul_one] at h
  rw [sub_eq_add_neg,add_comm]
  exact h

theorem polarized_inverse_rank_bound
    (K R : End F V) (K₁ K₂ M₂ : W → End F V) (M₁ : W →ₗ[F] End F V)
    (N : W → F)
    (h0 : R*K = 0)
    (h1 : ∀ w, R*K₁ w + M₁ w*K = 0)
    (h2 : ∀ w, K*M₂ w + K₁ w*M₁ w + K₂ w*R = N w • 1)
    (hAdd : ∀ w v, K₂ (w+v) = K₂ w + K₂ v)
    (p q : W) (hPolar : N (p+q) - N p - N q ≠ 0) :
    finrank F R.range ≤ 2 * finrank F K.range := by
  have hJet (w : W) : R*K₂ w*R - M₁ w*K*M₁ w = N w • R :=
    normalized_inverse_second_order_identity K R (K₁ w) (K₂ w) (M₁ w) (M₂ w) (N w) h0 (h1 w) (h2 w)
  let B := M₁ p*K*M₁ q
  let C := M₁ q*K*M₁ p
  have hCross : (N (p+q) - N p - N q) • R = -(B+C) := by
    rw [sub_smul,sub_smul,← hJet (p+q),← hJet p,← hJet q,hAdd,map_add]
    change _ = -(M₁ p*K*M₁ q + M₁ q*K*M₁ p)
    noncomm_ring
  have hDim : R.range = (B+C).range := by
    rw [← LinearMap.range_smul R _ hPolar,hCross,← neg_one_smul F,LinearMap.range_smul _ _ (neg_ne_zero.mpr one_ne_zero)]
  have hB := finrank_end_product_le_middle (M₁ p) K (M₁ q)
  have hC := finrank_end_product_le_middle (M₁ q) K (M₁ p)
  have hSum := finrank_end_sum_le_sum B C
  change finrank F B.range ≤ finrank F K.range at hB
  change finrank F C.range ≤ finrank F K.range at hC
  rw [hDim]
  omega

end OctonionRank
