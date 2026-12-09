import OctonionRank.LowerBound.FiveCircuitRadicalC

/-! Abstract label counts from the polarized Schur inequality, for inactive labels with zero
Gale rows all on the input side, or all on the output side. The exactness hypotheses relate the
kernel and image of the base slice `A0 = C D B` to those of the adjugate coefficient `G0`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z Wd : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  [AddCommGroup Wd] [Module F Wd]

/-- Input-side residue: an inactive label with an input supported on it has its output column
killed by `G0`. -/
theorem schur_input_residue (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F)
    (α : Wd →ₗ[F] (ι → F)) (G0 : Z →ₗ[F] Y) (G1 : Wd →ₗ[F] (Z →ₗ[F] Y))
    (h1' : ∀ w y, G1 w (C (termDiagonal a (B y))) + G0 (C (termDiagonal (α w) (B y))) = 0)
    (j : ι) (hj : a j = 0) (y : Y) (hy : B y = Pi.single j 1) (w : Wd) (hw : α w j ≠ 0) :
    G0 (C (Pi.single j 1)) = 0 := by
  have e := h1' w y
  rw [hy, termDiagonal_single, hj, zero_smul, map_zero, map_zero, zero_add, termDiagonal_single,
    map_smul, map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left hw

/-- Output-side residue: an inactive label with zero coordinate on `ker C` vanishes on the image
of `G0`. -/
theorem schur_output_residue (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F)
    (α : Wd →ₗ[F] (ι → F)) (G0 : Z →ₗ[F] Y) (G1 : Wd →ₗ[F] (Z →ₗ[F] Y))
    (h1 : ∀ w z, C (termDiagonal a (B (G1 w z))) + C (termDiagonal (α w) (B (G0 z))) = 0)
    (j : ι) (hj : a j = 0) (hC : ∀ u ∈ LinearMap.ker C, u j = 0) (w : Wd) (hw : α w j ≠ 0)
    (t : Z) : B (G0 t) j = 0 := by
  have e := h1 w t
  rw [← map_add] at e
  have hu := hC _ e
  change a j * B (G1 w t) j + α w j * B (G0 t) j = 0 at hu
  rw [hj, zero_mul, zero_add] at hu
  exact (mul_eq_zero.mp hu).resolve_left hw

variable [CharP F 2] [DecidableEq F]

/-- **Input-side count.** -/
theorem schur_count_input [FiniteDimensional F Y] [FiniteDimensional F Z]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (α : Wd →ₗ[F] (ι → F))
    (G0 : Z →ₗ[F] Y) (G1 : Wd →ₗ[F] (Z →ₗ[F] Y)) (G2 : Wd → (Z →ₗ[F] Y)) (n : Wd → F)
    (h0 : ∀ z, C (termDiagonal a (B (G0 z))) = 0)
    (h0' : ∀ y, G0 (C (termDiagonal a (B y))) = 0)
    (h1 : ∀ w z, C (termDiagonal a (B (G1 w z))) + C (termDiagonal (α w) (B (G0 z))) = 0)
    (h1' : ∀ w y, G1 w (C (termDiagonal a (B y))) + G0 (C (termDiagonal (α w) (B y))) = 0)
    (h2 : ∀ w z, C (termDiagonal a (B (G2 w z))) + C (termDiagonal (α w) (B (G1 w z))) =
      n w • z)
    (h2' : ∀ w y, G2 w (C (termDiagonal a (B y))) + G1 w (C (termDiagonal (α w) (B y))) =
      n w • y)
    (p q : Wd) (hpq : n (p + q) - n p - n q ≠ 0)
    (hB : Function.Injective B)
    (hJ : ∀ j, a j = 0 → (∃ y, B y = Pi.single j 1) ∧ ∃ w, α w j ≠ 0)
    (hCD : Function.Surjective (C ∘ₗ termDiagonal a))
    (hExact : ∀ t, G0 t = 0 → t ∈ LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B)) :
    finrank F (LinearMap.range G0) + 2 * finrank F Y ≤
      2 * (finrank F (LinearMap.ker C) + finrank F (LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B))) +
        (Finset.univ.filter (fun j => a j = 0)).card := by
  have hPol := schur_polarized_rank_bound B C a α G0 G1 G2 n h0 h0' h1 h1' h2 h2'
    (fun j hj => Or.inl (hJ j hj)) p q hpq
  have hLead := schur_lead_rank_ge B C a G0 hCD
  have hKerDB := finrank_ker_diagonal_comp_le B a hB
  have hComp := schur_comparison_rank_add_le B C a hB
    (fun j hj => Or.inl (by obtain ⟨⟨y, hy⟩, _⟩ := hJ j hj; exact ⟨y, hy⟩))
  have hCol : ∀ j, a j = 0 → C (Pi.single j 1) ∈ LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) := by
    intro j hj
    obtain ⟨⟨y, hy⟩, w, hw⟩ := hJ j hj
    exact hExact _ (schur_input_residue B C a α G0 G1 h1' j hj y hy w hw)
  have hKer := completed_slice_kernel_ge_of_columns B C a hCol
  omega

/-- **Output-side count.** -/
theorem schur_count_output [FiniteDimensional F Y] [FiniteDimensional F Z]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (α : Wd →ₗ[F] (ι → F))
    (G0 : Z →ₗ[F] Y) (G1 : Wd →ₗ[F] (Z →ₗ[F] Y)) (G2 : Wd → (Z →ₗ[F] Y)) (n : Wd → F)
    (h0 : ∀ z, C (termDiagonal a (B (G0 z))) = 0)
    (h0' : ∀ y, G0 (C (termDiagonal a (B y))) = 0)
    (h1 : ∀ w z, C (termDiagonal a (B (G1 w z))) + C (termDiagonal (α w) (B (G0 z))) = 0)
    (h1' : ∀ w y, G1 w (C (termDiagonal a (B y))) + G0 (C (termDiagonal (α w) (B y))) = 0)
    (h2 : ∀ w z, C (termDiagonal a (B (G2 w z))) + C (termDiagonal (α w) (B (G1 w z))) =
      n w • z)
    (h2' : ∀ w y, G2 w (C (termDiagonal a (B y))) + G1 w (C (termDiagonal (α w) (B y))) =
      n w • y)
    (p q : Wd) (hpq : n (p + q) - n p - n q ≠ 0)
    (hB : Function.Injective B)
    (hJ : ∀ j, a j = 0 → (∀ u ∈ LinearMap.ker C, u j = 0) ∧ ∃ w, α w j ≠ 0)
    (hDB : Function.Injective (termDiagonal a ∘ₗ B))
    (hExact : ∀ y, C (termDiagonal a (B y)) = 0 → ∃ t, y = G0 t) :
    finrank F (LinearMap.range (G0 ∘ₗ C ∘ₗ termDiagonal a)) ≤
      2 * (finrank F (LinearMap.ker C) - finrank F (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B))) := by
  have hPol := schur_polarized_rank_bound B C a α G0 G1 G2 n h0 h0' h1 h1' h2 h2'
    (fun j hj => Or.inr (hJ j hj).1) p q hpq
  have hLead := schur_lead_rank_ge' B C a G0
  have hKerDB : finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hDB, finrank_bot]
  have hComp := schur_comparison_rank_add_le B C a hB (fun j hj => Or.inr (hJ j hj).1)
  have hVan : ∀ j, a j = 0 → ∀ y ∈ LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B), B y j = 0 := by
    intro j hj y hy
    obtain ⟨t, rfl⟩ := hExact y hy
    obtain ⟨hC, w, hw⟩ := hJ j hj
    exact schur_output_residue B C a α G0 G1 h1 j hj hC w hw t
  have hKer := completed_slice_kernel_ge_of_vanishing B C a hVan
  omega

end OctonionRank
