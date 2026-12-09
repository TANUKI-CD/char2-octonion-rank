import OctonionRank.LowerBound.CuspQuarticCore
import OctonionRank.LowerBound.RegularTenFlatSemilinear
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.ComputeDegree

/-! The parametrized curve of the common-factor branch.  The three parameter covectors are
polynomials in `X` of degrees two, one, and one; their cross product `ρ` is a vector of
polynomials of degree at most four, orthogonal to them identically.  A label whose parameter is
not a base point of `ρ` is a nonzero multiple of the value of `ρ` at its parameter. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

/-- Pullback of a covector along a vector of polynomials. -/
noncomputable def pull (σ : Fin 4 → F[X]) (u : Vec 4 F) : F[X] := ∑ k, C (u k) * σ k

/-- Value of a vector of polynomials. -/
noncomputable def vev (σ : Fin 4 → F[X]) (a : F) : Vec 4 F := fun k => (σ k).eval a

theorem pull_eval (σ : Fin 4 → F[X]) (u : Vec 4 F) (a : F) :
    (pull σ u).eval a = dot u (vev σ a) := by
  simp [pull, vev, dot, eval_finsetSum]

theorem pull_add (σ : Fin 4 → F[X]) (u v : Vec 4 F) : pull σ (u + v) = pull σ u + pull σ v := by
  simp [pull, add_mul, Finset.sum_add_distrib]

theorem pull_smul (σ : Fin 4 → F[X]) (c : F) (u : Vec 4 F) : pull σ (c • u) = C c * pull σ u := by
  simp [pull, Finset.mul_sum, mul_assoc]

theorem pull_derivative (σ : Fin 4 → F[X]) (u : Vec 4 F) :
    derivative (pull σ u) = pull (fun k => derivative (σ k)) u := by
  simp [pull, derivative_mul]

theorem pull_mul (g : F[X]) (σ : Fin 4 → F[X]) (u : Vec 4 F) :
    pull (fun k => g * σ k) u = g * pull σ u := by
  simp only [pull, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pull_natDegree_le {σ : Fin 4 → F[X]} {n : ℕ} (h : ∀ k, (σ k).natDegree ≤ n)
    (u : Vec 4 F) : (pull σ u).natDegree ≤ n := by
  unfold pull
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le _ _).trans (h k)

theorem two_eq_zero_field [CharP F 2] : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2
  simpa using this

theorem two_eq_zero_poly [CharP F 2] : (2 : F[X]) = 0 := by
  rw [← map_ofNat C 2, two_eq_zero_field, C_0]

/-- A covector killing four labels is zero; consequently labels are nonzero. -/
theorem exists_kill_three (a b c : Vec 4 F) : ∃ l : Vec 4 F, l ≠ 0 ∧ dot l a = 0 ∧ dot l b = 0 ∧
    dot l c = 0 := by
  have hle : finrank F (Submodule.span F (Set.range ![a, b, c])) < 4 := by
    have h := finrank_range_le_card (R := F) ![a, b, c]
    rw [Fintype.card_fin] at h
    change finrank F (Submodule.span F (Set.range ![a, b, c])) ≤ 3 at h
    omega
  obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec _ hle
  exact ⟨l, hl, hperp _ (Submodule.subset_span ⟨0, rfl⟩),
    hperp _ (Submodule.subset_span ⟨1, rfl⟩), hperp _ (Submodule.subset_span ⟨2, rfl⟩)⟩

theorem cross3_natDegree_le {u v w : Fin 4 → F[X]} {a b c : ℕ} (hu : ∀ i, (u i).natDegree ≤ a)
    (hv : ∀ i, (v i).natDegree ≤ b) (hw : ∀ i, (w i).natDegree ≤ c) (k : Fin 4) :
    (cross3 u v w k).natDegree ≤ a + b + c := by
  have t : ∀ i j l, (u i * v j * w l).natDegree ≤ a + b + c := fun i j l =>
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (hu i) (hv j)) (hw l)
  have dA : ∀ {p q : F[X]}, p.natDegree ≤ a + b + c → q.natDegree ≤ a + b + c →
      (p + q).natDegree ≤ a + b + c := fun h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have dS : ∀ {p q : F[X]}, p.natDegree ≤ a + b + c → q.natDegree ≤ a + b + c →
      (p - q).natDegree ≤ a + b + c := fun h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 h2)
  have dN : ∀ {p : F[X]}, p.natDegree ≤ a + b + c → (-p).natDegree ≤ a + b + c :=
    fun h => by rw [natDegree_neg]; exact h
  fin_cases k
  · exact dA (dS (dS (dA (dA (dN (t 1 2 3)) (t 1 3 2)) (t 2 1 3)) (t 2 3 1)) (t 3 1 2)) (t 3 2 1)
  · exact dS (dA (dA (dS (dS (t 0 2 3) (t 0 3 2)) (t 2 0 3)) (t 2 3 0)) (t 3 0 2)) (t 3 2 0)
  · exact dA (dS (dS (dA (dA (dN (t 0 1 3)) (t 0 3 1)) (t 1 0 3)) (t 1 3 0)) (t 3 0 1)) (t 3 1 0)
  · exact dS (dA (dA (dS (dS (t 0 1 2) (t 0 2 1)) (t 1 0 2)) (t 1 2 0)) (t 2 0 1)) (t 2 1 0)

namespace CuspCore

variable (D : CuspCore F)

theorem r_ne_zero (t : Fin 10) : D.r t ≠ 0 := by
  classical
  intro h0
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 10), S.card = 3 ∧ t ∉ S := by
    refine ⟨(Finset.univ.erase t).filter (fun s => s.val < (if t.val < 3 then 4 else 3)), ?_, ?_⟩
    · fin_cases t <;> decide
    · simp
  obtain ⟨hS3, htS⟩ := hS
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS3
  obtain ⟨l, hl, h1, h2, h3⟩ := exists_kill_three (D.r s₁) (D.r s₂) (D.r s₃)
  apply hl
  apply D.four l (insert t {s₁, s₂, s₃})
  · rw [Finset.card_insert_of_notMem htS]; rw [Finset.card_eq_three.mpr ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩]
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rw [h0]; simp [dot]
    exacts [h1, h2, h3]

/-- The polynomial parameter covectors. -/
noncomputable def P1 : Fin 4 → F[X] := fun i => C (D.xB i) + X ^ 2 * C (D.xA i)
noncomputable def P2 : Fin 4 → F[X] := fun i => C (D.lB i) + X * C (D.lA i)
noncomputable def P3 : Fin 4 → F[X] := fun i => C (D.mB i) + X * C (D.mA i)

/-- The curve. -/
noncomputable def rho : Fin 4 → F[X] := cross3 D.P1 D.P2 D.P3

theorem vev_rho (a : F) : vev D.rho a = cross3 (D.c1 a) (D.c2 a) (D.c3 a) := by
  funext k
  have h := cross3_map (Polynomial.evalRingHom a) D.P1 D.P2 D.P3 k
  simp only [coe_evalRingHom] at h
  simp only [vev, rho, h]
  congr 1 <;> funext i <;> simp [P1, P2, P3, c1, c2, c3] <;> ring

theorem P1_natDegree (i : Fin 4) : (D.P1 i).natDegree ≤ 2 := by
  simp only [P1]; compute_degree

theorem P2_natDegree (i : Fin 4) : (D.P2 i).natDegree ≤ 1 := by
  simp only [P2]; compute_degree

theorem P3_natDegree (i : Fin 4) : (D.P3 i).natDegree ≤ 1 := by
  simp only [P3]; compute_degree

theorem rho_natDegree (k : Fin 4) : (D.rho k).natDegree ≤ 4 :=
  cross3_natDegree_le D.P1_natDegree D.P2_natDegree D.P3_natDegree k

/-- The orthogonality identities, as identities of pullbacks. -/
theorem pull_rho_xB [CharP F 2] : pull D.rho D.xB = X ^ 2 * pull D.rho D.xA := by
  have h := pair_cross_left D.P1 D.P2 D.P3
  simp only [pair, P1] at h
  have e : pull D.rho D.xB + X ^ 2 * pull D.rho D.xA = 0 := by
    rw [← h]; simp only [pull, rho, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination e - X ^ 2 * pull D.rho D.xA * two_eq_zero_poly (F := F)

theorem pull_rho_lB [CharP F 2] : pull D.rho D.lB = X * pull D.rho D.lA := by
  have h := pair_cross_mid D.P1 D.P2 D.P3
  simp only [pair, P2] at h
  have e : pull D.rho D.lB + X * pull D.rho D.lA = 0 := by
    rw [← h]; simp only [pull, rho, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination e - X * pull D.rho D.lA * two_eq_zero_poly (F := F)

theorem pull_rho_mB [CharP F 2] : pull D.rho D.mB = X * pull D.rho D.mA := by
  have h := pair_cross_right D.P1 D.P2 D.P3
  simp only [pair, P3] at h
  have e : pull D.rho D.mB + X * pull D.rho D.mA = 0 := by
    rw [← h]; simp only [pull, rho, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination e - X * pull D.rho D.mA * two_eq_zero_poly (F := F)

/-- A label is killed by the parameter covectors at its parameter. -/
theorem pair_c1 (t : Fin 10) : pair (D.c1 (D.τ t)) (D.r t) = 0 := by
  rw [← D.par1 t]; simp [pair, c1, dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem pair_c2 (t : Fin 10) : pair (D.c2 (D.τ t)) (D.r t) = 0 := by
  rw [← D.par2 t]; simp [pair, c2, dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem pair_c3 (t : Fin 10) : pair (D.c3 (D.τ t)) (D.r t) = 0 := by
  rw [← D.par3 t]; simp [pair, c3, dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- A vector killed by three covectors with nonzero cross product is a multiple of it. -/
theorem eq_smul_cross {u v w z : Vec 4 F} (hu : pair u z = 0) (hv : pair v z = 0)
    (hw : pair w z = 0) (hc : cross3 u v w ≠ 0) : ∃ μ : F, z = μ • cross3 u v w := by
  obtain ⟨k, hk⟩ : ∃ k, cross3 u v w k ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  refine ⟨z k / cross3 u v w k, funext fun i => ?_⟩
  have := cross3_cramer u v w z hu hv hw i k
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

/-- A label off the base points lies on the curve. -/
theorem label_on_curve (t : Fin 10) (ht : vev D.rho (D.τ t) ≠ 0) :
    ∃ μ : F, μ ≠ 0 ∧ D.r t = μ • vev D.rho (D.τ t) := by
  rw [vev_rho] at ht ⊢
  obtain ⟨μ, hμ⟩ := eq_smul_cross (D.pair_c1 t) (D.pair_c2 t) (D.pair_c3 t) ht
  refine ⟨μ, ?_, hμ⟩
  rintro rfl
  exact D.r_ne_zero t (by rw [hμ, zero_smul])

end CuspCore

end OctonionRank
