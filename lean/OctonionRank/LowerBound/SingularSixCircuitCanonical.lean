import OctonionRank.LowerBound.SingularSixCircuitSetup
import OctonionRank.LowerBound.SingularSixCanonicalEnd

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The full contraction of the Zorn product expands over the decomposition. -/
theorem zorn_dot_decomposition {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x y z : Vec 8 F) :
    dot (zorn x y) z = ∑ t, dot (d.a t) x * dot (d.b t) y * dot (d.c t) z := by
  rw [← eval_zornTensor,d.eval_eq]
  have h (P : Fin r → F) : dot (fun o => ∑ t, P t * d.c t o) z = ∑ t, P t * dot (d.c t) z := by
    simp only [dot,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun o _ => by ring))
  exact h (fun t => dot (d.a t) x * dot (d.b t) y)

/-- Inputs killing complementary label sets in the first two modes have zero product. -/
theorem zorn_eq_zero_of_complementary_kernels {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (A B : Finset (Fin r))
    (hAB : ∀ t, t ∈ A ∨ t ∈ B) {x y : Vec 8 F} (hx : x ∈ labelKernel d.a A)
    (hy : y ∈ labelKernel d.b B) : zorn x y = 0 := by
  rw [← eval_zornTensor,d.eval_eq]
  funext o
  apply Finset.sum_eq_zero
  intro t _
  rcases hAB t with h | h
  · rw [(mem_labelKernel _ _ _).mp hx t h]; ring
  · rw [(mem_labelKernel _ _ _).mp hy t h]; ring

/-- Inputs and an output covector killing covering label sets have zero full contraction. -/
theorem zorn_dot_eq_zero_of_covering_kernels {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (A B C : Finset (Fin r))
    (hABC : ∀ t, t ∈ A ∨ t ∈ B ∨ t ∈ C) {x y z : Vec 8 F}
    (hx : ∀ t ∈ A, dot (d.a t) x = 0) (hy : ∀ t ∈ B, dot (d.b t) y = 0)
    (hz : ∀ t ∈ C, dot (d.c t) z = 0) : dot (zorn x y) z = 0 := by
  rw [zorn_dot_decomposition d]
  apply Finset.sum_eq_zero
  intro t _
  rcases hABC t with h | h | h
  · rw [hx t h]; ring
  · rw [hy t h]; ring
  · rw [hz t h]; ring

theorem eval_zero_iff_symm {r : ℕ} (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0) :
    ∀ x i, dot (v i) x = 0 ↔ dot (u i) (e.symm x) = 0 := by
  intro x i
  rw [hEval,LinearEquiv.apply_symm_apply]

section Canonical

theorem canonical_e0_mem : (![1,0,0,0,0,0,0,0] : Vec 8 F) ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) :=
  (mem_canonicalSingularThreeSpace _).mpr (by simp)

theorem canonical_e1_mem : (![0,1,0,0,0,0,0,0] : Vec 8 F) ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) :=
  (mem_canonicalSingularThreeSpace _).mpr (by simp)

theorem canonical_e2_mem : (![0,0,1,0,0,0,0,0] : Vec 8 F) ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) :=
  (mem_canonicalSingularThreeSpace _).mpr (by simp)

/-- The common right annihilator of `⟨e₀,e₁,e₂⟩` is the coordinate line of index six. -/
theorem zorn_canonical_right_annihilator (y : Vec 8 F)
    (hy : ∀ w ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), zorn w y = 0) :
    ∀ i : Fin 8, i ≠ 6 → y i = 0 := by
  have h0 := hy _ canonical_e0_mem
  have h1 := hy _ canonical_e1_mem
  have h2 := hy _ canonical_e2_mem
  intro i hi
  fin_cases i
  · simpa [zorn] using congrFun h0 0
  · simpa [zorn] using congrFun h0 1
  · simpa [zorn] using congrFun h0 2
  · simpa [zorn] using congrFun h0 3
  · simpa [zorn] using congrFun h1 0
  · simpa [zorn] using congrFun h2 0
  · exact absurd rfl hi
  · simpa [zorn] using congrFun h1 1

/-- The output covectors annihilating all products with `⟨e₀,e₁,e₂⟩` are multiples of the last
coordinate. -/
theorem zorn_canonical_output_annihilator (z : Vec 8 F)
    (hz : ∀ w ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), ∀ y, dot (zorn w y) z = 0) :
    ∀ i : Fin 8, i ≠ 7 → z i = 0 := by
  intro i hi
  fin_cases i
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e0_mem ![1,0,0,0,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e0_mem ![0,1,0,0,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e0_mem ![0,0,1,0,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e0_mem ![0,0,0,1,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e2_mem ![0,0,0,1,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e1_mem ![0,0,0,1,0,0,0,0]
  · simpa [zorn,dot,Fin.sum_univ_succ] using hz _ canonical_e1_mem ![0,0,1,0,0,0,0,0]
  · exact absurd rfl hi

theorem zorn_missing_lines_contraction (x y z : Vec 8 F) (hy : ∀ i : Fin 8, i ≠ 6 → y i = 0)
    (hz : ∀ i : Fin 8, i ≠ 7 → z i = 0) : dot (zorn x y) z = 0 := by
  simp [dot,zorn,Fin.sum_univ_succ,hy 1 (by decide),hy 2 (by decide),hy 3 (by decide),
    hy 7 (by decide),hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),
    hz 4 (by decide),hz 5 (by decide),hz 6 (by decide)]

theorem zorn_second_kernel_against_last_coordinate (p z : Vec 8 F)
    (hz : ∀ i : Fin 8, i ≠ 7 → z i = 0) (hz7 : z 7 ≠ 0) (h : ∀ x, dot (zorn x p) z = 0) :
    p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 7 = 0 := by
  have key (x : Vec 8 F) : zorn x p 7 = 0 := by
    have hx := h x
    have e : dot (zorn x p) z = zorn x p 7 * z 7 := by
      simp [dot,Fin.sum_univ_succ,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),
        hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide)]
    rw [e] at hx
    exact (mul_eq_zero.mp hx).resolve_right hz7
  refine ⟨?_,?_,?_,?_⟩
  · simpa [zorn] using key ![0,0,0,0,1,0,0,0]
  · simpa [zorn] using key ![0,0,0,0,0,1,0,0]
  · simpa [zorn] using key ![0,0,0,0,0,0,1,0]
  · simpa [zorn] using key ![0,0,0,0,0,0,0,1]

theorem zorn_output_kernel_against_sixth_coordinate (y ζ : Vec 8 F)
    (hy : ∀ i : Fin 8, i ≠ 6 → y i = 0) (hy6 : y 6 ≠ 0) (h : ∀ x, dot (zorn x y) ζ = 0) :
    ζ 0 = 0 ∧ ζ 1 = 0 ∧ ζ 2 = 0 ∧ ζ 6 = 0 := by
  have hy' : y = ![0,0,0,0,0,0,y 6,0] := by
    funext i
    fin_cases i <;> simp [hy 0 (by decide),hy 1 (by decide),hy 2 (by decide),hy 3 (by decide),
      hy 4 (by decide),hy 5 (by decide),hy 7 (by decide)]
  have key (x : Vec 8 F) : dot (zorn x y) ζ = y 6 * (x 3 * ζ 0 - x 5 * ζ 1 + x 4 * ζ 2 + x 7 * ζ 6) := by
    rw [hy']
    simp [dot,zorn,Fin.sum_univ_succ]
    ring
  have k (x : Vec 8 F) : x 3 * ζ 0 - x 5 * ζ 1 + x 4 * ζ 2 + x 7 * ζ 6 = 0 := by
    have := h x
    rw [key] at this
    exact (mul_eq_zero.mp this).resolve_left hy6
  refine ⟨?_,?_,?_,?_⟩
  · simpa using k ![0,0,0,1,0,0,0,0]
  · simpa using k ![0,0,0,0,0,1,0,0]
  · simpa using k ![0,0,0,0,1,0,0,0]
  · simpa using k ![0,0,0,0,0,0,0,1]

end Canonical

end OctonionRank
