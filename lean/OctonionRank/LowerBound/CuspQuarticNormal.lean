import OctonionRank.LowerBound.CuspQuarticOnCurve
import OctonionRank.LowerBound.RegularTenFlatCuspStatement
import Mathlib.RingTheory.Polynomial.Basic

/-! From a cusp to the normal form.  Let a curve `σ` of degree at most four carry all ten
labels at distinct parameters, with a cusp at `a` (the derivative vector at `a` is a multiple
`κ` of the value) and no label at `a`.  Then the pullbacks of covectors along `σ` are exactly the
polynomials `f` of degree at most four with `f'(a) = κ f(a)`, a space spanned by
`1 + κ(X-a), (X-a)², (X-a)³, (X-a)⁴`; pulling this basis back gives the cuspidal normal form. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

/-- Pullback along a curve as a linear map. -/
noncomputable def pullL (σ : Fin 4 → F[X]) : Vec 4 F →ₗ[F] F[X] where
  toFun := pull σ
  map_add' := pull_add σ
  map_smul' c u := by rw [pull_smul, RingHom.id_apply, smul_eq_C_mul]

/-- The tangent condition at `a` with slope `κ`. -/
noncomputable def tanφ (a κ : F) : F[X] →ₗ[F] F :=
  (leval a).comp derivative - κ • leval a

theorem tanφ_apply (a κ : F) (f : F[X]) :
    tanφ a κ f = (derivative f).eval a - κ * f.eval a := by
  simp [tanφ, leval_apply]

theorem finrank_degreeLT_five : finrank F (degreeLT F 5) = 5 := by
  rw [(degreeLTEquiv F 5).finrank_eq, Module.finrank_fin_fun]

/-- The polynomials of the cuspidal section space at `a`. -/
noncomputable def cuspSec (κ a : F) : Fin 4 → F[X] :=
  ![1 + C κ * (X - C a), (X - C a) ^ 2, (X - C a) ^ 3, (X - C a) ^ 4]

theorem cuspSec_eval (κ a z : F) (k : Fin 4) :
    (cuspSec κ a k).eval z = cuspCurve κ (z - a) k := by
  fin_cases k <;> simp [cuspSec, cuspCurve]

namespace CuspCore

variable (D : CuspCore F)

theorem pullL_injective {σ : Fin 4 → F[X]} {μ s : Fin 10 → F}
    (h : D.OnCurve σ Finset.univ μ s) : Function.Injective (pullL σ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  exact D.form_zero h (by simp) hu

/-- The finite normal form. -/
theorem normal_form_of_cusp [CharP F 2] {σ : Fin 4 → F[X]} (hdeg : ∀ k, (σ k).natDegree ≤ 4)
    {μ s : Fin 10 → F} (hμ : ∀ t, μ t ≠ 0) (h : D.OnCurve σ Finset.univ μ s)
    (hs : Function.Injective s) (a κ : F)
    (hcusp : vev (fun k => derivative (σ k)) a = κ • vev σ a) (ha : ∀ t, s t ≠ a) :
    ∃ (c : Fin 4 → Vec 4 F) (κ : F) (τ lam : Fin 10 → F),
      LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) (D.r t) = lam t * cuspCurve κ (τ t) k := by
  classical
  set K : Submodule F F[X] := degreeLT F 5 ⊓ LinearMap.ker (tanφ a κ) with hK
  have hEK : LinearMap.range (pullL σ) ≤ K := by
    rintro _ ⟨u, rfl⟩
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_degreeLT]
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
        (pull_natDegree_le hdeg u))).trans_lt (by decide)
    · rw [LinearMap.mem_ker, tanφ_apply]
      change (derivative (pull σ u)).eval a - κ * (pull σ u).eval a = 0
      rw [pull_derivative, pull_eval, pull_eval, hcusp]
      simp [dot, Finset.mul_sum, mul_left_comm]
  have hKlt : K < degreeLT F 5 := by
    refine lt_of_le_of_ne inf_le_left fun hEq => ?_
    have hmem : X - C a ∈ degreeLT F 5 := by
      rw [mem_degreeLT, degree_X_sub_C]; decide
    rw [← hEq] at hmem
    have := (Submodule.mem_inf.mp hmem).2
    rw [LinearMap.mem_ker, tanφ_apply] at this
    simp at this
  have : FiniteDimensional F (degreeLT F 5) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F 5).symm
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le inf_le_left
  have hEq : LinearMap.range (pullL σ) = K := by
    apply Submodule.eq_of_le_of_finrank_le hEK
    rw [LinearMap.finrank_range_of_inj (D.pullL_injective h), Module.finrank_fin_fun]
    have := Submodule.finrank_lt_finrank_of_lt hKlt
    rw [finrank_degreeLT_five] at this
    omega
  have hsec : ∀ k, cuspSec κ a k ∈ K := by
    intro k
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_degreeLT]
      have hk : (cuspSec κ a k).natDegree ≤ 4 := by
        fin_cases k
        · simp only [cuspSec, Matrix.cons_val_zero]
          exact natDegree_add_le_of_degree_le (by simp)
            ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C]; norm_num))
        all_goals simp only [cuspSec, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
        all_goals compute_degree!
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hk)).trans_lt (by decide)
    · rw [LinearMap.mem_ker, tanφ_apply]
      fin_cases k <;> simp [cuspSec, derivative_pow]
  have hc : ∀ k, ∃ c : Vec 4 F, pull σ c = cuspSec κ a k := by
    intro k
    have := hsec k
    rw [← hEq] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc⟩
  choose c hc using hc
  have hcurve : ∀ t k, dot (c k) (D.r t) = μ t * cuspCurve κ (s t - a) k := by
    intro t k
    rw [D.dot_onCurve h _ (Finset.mem_univ t), hc k, cuspSec_eval]
  refine ⟨c, κ, fun t => s t - a, μ, ?_, ?_, fun t => sub_ne_zero.mpr (ha t), hcurve⟩
  · rw [Fintype.linearIndependent_iff]
    intro β hβ
    have hpoly : ∑ k, C (β k) * cuspSec κ a k = 0 := by
      have := congrArg (pullL σ) hβ
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_C_mul]
      change C (β k) * cuspSec κ a k = C (β k) * pull σ (c k)
      rw [hc k]
    have hcomp := congrArg (fun p => p.comp (X + C a)) hpoly
    simp only [zero_comp, sum_comp, mul_comp, C_comp, cuspSec, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      add_comp, one_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right] at hcomp
    have e0 := congrArg (fun p => coeff p 0) hcomp
    have e2 := congrArg (fun p => coeff p 2) hcomp
    have e3 := congrArg (fun p => coeff p 3) hcomp
    have e4 := congrArg (fun p => coeff p 4) hcomp
    simp [coeff_X_pow, coeff_X, coeff_C, coeff_one] at e0 e2 e3 e4
    intro k; fin_cases k
    · simpa using e0
    · simpa using e2
    · simpa using e3
    · simpa using e4
  · intro t t' htt
    exact hs (by simpa using htt)

end CuspCore

end OctonionRank
