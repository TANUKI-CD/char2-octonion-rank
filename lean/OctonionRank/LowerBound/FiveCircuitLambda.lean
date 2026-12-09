import OctonionRank.LowerBound.FiveCircuitLambdaSetup
import Mathlib.Tactic.Module

/-! Expansion lemmas and radical facts for the proof that the form `λ(w) = q(L̄_w p)`
vanishes on the polar radical `R`.

At a radical input `x` with `λ(x) ≠ 0` and all eleven core labels active, the compressed
slice has rank four on the seven-dimensional `U`, and the adjugate coefficient `Adj(x)` has
rank three. The adjugate scalar `N λ` has order two along every line through `x`, with
quadratic coefficient `λ(x) N(w)`. The polarized Schur inequality then gives `3 ≤ 2·1`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

section Expand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

omit [Fintype ι] [DecidableEq ι] in
theorem termDiagonal_smul' (s : F) (b : ι → F) : termDiagonal (s • b) = s • termDiagonal b := by
  apply LinearMap.ext; intro x; funext i
  change (s * b i) * x i = s * (b i * x i)
  ring

theorem slice_expand3 (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a b : ι → F)
    (g₀ g₁ g₂ : Y) (s : F) :
    C (termDiagonal (a + s • b) (B (g₀ + s • g₁ + s ^ 2 • g₂))) =
      C (termDiagonal a (B g₀)) + s • (C (termDiagonal a (B g₁)) + C (termDiagonal b (B g₀))) +
        s ^ 2 • (C (termDiagonal a (B g₂)) + C (termDiagonal b (B g₁))) +
          s ^ 3 • C (termDiagonal b (B g₂)) := by
  simp only [termDiagonal_add, termDiagonal_smul', map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

theorem adj_expand3 (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a b : ι → F)
    (G₀ G₁ G₂ : Z →ₗ[F] Y) (x : Y) (s : F) :
    (G₀ + s • G₁ + s ^ 2 • G₂) (C (termDiagonal (a + s • b) (B x))) =
      G₀ (C (termDiagonal a (B x))) + s • (G₁ (C (termDiagonal a (B x))) + G₀ (C (termDiagonal b (B x)))) +
        s ^ 2 • (G₂ (C (termDiagonal a (B x))) + G₁ (C (termDiagonal b (B x)))) +
          s ^ 3 • G₂ (C (termDiagonal b (B x))) := by
  simp only [termDiagonal_add, termDiagonal_smul', map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

end Expand

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

theorem adjMap_expand (sp : FiveSparse d E u v e₁ e₂ y z) (x w : Vec 8 F)
    (W : Submodule F (Vec 8 F)) (hw : w ∈ W) (s : F) :
    sp.adjMap (x + s • w) = sp.adjMap x + s • sp.adj1Map x W ⟨w, hw⟩ + s ^ 2 • sp.adjMap w := by
  apply LinearMap.ext; intro t; apply Subtype.ext
  change sp.adj (x + s • w) t = sp.adj x t + s • sp.adj1 x w t + s ^ 2 • sp.adj w t
  exact sp.adj_expand x w t s

variable [CharP F 2] [IsAlgClosed F]

theorem lam_x_facts (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) :
    dot (d.a e₁) x = 0 ∧ dot (d.a e₂) x = 0 := by
  rcases sp.halves with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 x ⟨hxR.1, hxR.2.1⟩, h2 x ⟨hxR.1, hxR.2.2⟩⟩
  · exact ⟨h1 x ⟨hxR.1, hxR.2.2⟩, h2 x ⟨hxR.1, hxR.2.1⟩⟩

/-- At a radical input, the output covector `z` kills every product. -/
theorem z_kills_radical_products (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) (t : Vec 8 F) :
    dot (zorn x t) z = 0 := by
  have hxW := sp.fr.radical_le hxR
  rw [zorn_local_term_sum d (Finset.univ \ E) x t (fun i hi => sp.fr.outside i hi x hxW),
    fiveCircuit_dot_sum_left]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h2 : i = e₂
  · rw [h2, (sp.lam_x_facts hxR).2, zero_mul, zero_mul]
  · rw [sp.hz i (by simpa using hi) h2, mul_zero]

/-- At a radical input, `y` lies in the kernel of the slice. -/
theorem y_in_radical_kernel (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) : zorn x y = 0 := by
  have hxW := sp.fr.radical_le hxR
  rw [zorn_local_term_sum d (Finset.univ \ E) x y (fun i hi => sp.fr.outside i hi x hxW)]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h1 : i = e₁
  · rw [h1, (sp.lam_x_facts hxR).1, zero_mul, zero_smul]
  · rw [sp.hy i (by simpa using hi) h1, mul_zero, zero_smul]

end FiveSparse

end OctonionRank
