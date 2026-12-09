import OctonionRank.LowerBound.EightLabelSlices

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] {r : ℕ}

theorem active_output_kernel_totallySingular
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x : Vec 8 F} (hx : x ≠ 0) :
    TotallySingular (labelKernel d.c (activeLabels d x)) := by
  intro z hz
  have hPair (y : Vec 8 F) : dot (zorn x y) z = 0 := by
    rw [← eval_zornTensor, d.eval_eq]
    change (∑ o, (∑ i, dot (d.a i) x * dot (d.b i) y * d.c i o) * z o) = 0
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum]
    change dot (d.a i) x * (dot (d.b i) y * dot (d.c i) z) = 0
    by_cases hi : i ∈ activeLabels d x
    · rw [(mem_labelKernel _ _ _).mp hz i hi, mul_zero, mul_zero]
    · have hn : dot (d.a i) x = 0 := by simpa only [mem_activeLabels, not_not] using hi
      rw [hn, zero_mul]
  have hMul : zorn (zornConjugate x) (polarDualCoordinates z) = 0 := by
    apply zornPolarForm_nondegenerate.1
    intro y
    change zornPolar (zorn (zornConjugate x) (polarDualCoordinates z)) y = 0
    rw [zornPolar_symm, ← zorn_polar_adjoint, zornPolar_polarDualCoordinates]
    exact hPair y
  have hq := zornNorm_eq_zero_of_mul_eq_zero_right (zornConjugate_ne_zero hx) hMul
  rwa [zornNorm_polarDualCoordinates] at hq

/-- Every five-element subset is independent and the six-label span has
dimension five, so the six positions form a minimal dependence. -/
def ZornSixLabelCircuit (v : Fin r → Vec 8 F) (S : Finset (Fin r)) : Prop :=
  S.card = 6 ∧ finrank F (labelSpan (F := F) v S) = 5 ∧
    ∀ i ∈ S, finrank F (labelSpan (F := F) v (S.erase i)) = 5

theorem zorn_six_active_null_gives_opposing_singular_circuits
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hB : ∀ I : Finset (Fin r), I.card = 5 → finrank F (labelSpan (F := F) d.b I) = 5)
    (hC : ∀ I : Finset (Fin r), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0)
    (hS : (activeLabels d x).card = 6) :
    let S := activeLabels d x
    (ZornSixLabelCircuit d.b S ∧ TotallySingular (labelKernel d.b S)) ∧
      (ZornSixLabelCircuit d.c S ∧ TotallySingular (labelKernel d.c S)) := by
  classical
  let S := activeLabels d x
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (show 0 < S.card by simp [S, hS])
  have hFive (j : Fin r) (hj : j ∈ S) : (S.erase j).card = 5 := by
    rw [Finset.card_erase_of_mem hj]
    exact congrArg (· - 1) hS
  have hIB := hB (S.erase i) (hFive i hi)
  have hIC := hC (S.erase i) (hFive i hi)
  have hDimB := Submodule.finrank_mono (labelSpan_mono (F := F) d.b (Finset.erase_subset i S))
  have hDimC := Submodule.finrank_mono (labelSpan_mono (F := F) d.c (Finset.erase_subset i S))
  have hRank := firstSlice_active_rank_lower d x
  rw [inputRows_rank, outputColumns_rank, firstSlice_zorn_rank_at_null hx hxq, hS] at hRank
  change finrank F (labelSpan (F := F) d.c S) + finrank F (labelSpan (F := F) d.b S) ≤ 4 + 6 at hRank
  have hDimB' : finrank F (labelSpan (F := F) d.b S) = 5 := by omega
  have hDimC' : finrank F (labelSpan (F := F) d.c S) = 5 := by omega
  exact ⟨⟨⟨hS, hDimB', fun j hj => hB (S.erase j) (hFive j hj)⟩,
      active_second_kernel_totallySingular d hx⟩,
    ⟨⟨hS, hDimC', fun j hj => hC (S.erase j) (hFive j hj)⟩,
      active_output_kernel_totallySingular d hx⟩⟩

end OctonionRank
