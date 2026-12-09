import OctonionRank.LowerBound.CuspQuarticInfinity
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The polynomial identities along `ρ` outside the coincident case.
* The Hodge quadric vanishes along `ρ`: `(α + βX²) P Yp + Xp (α' + β'X²) P + W² = 0`.
* The two split residuals `R₊ = P L² + Xp H²` and `R₋ = P M² + Yp G²` have degree at most ten
  and vanish at the ten parameters, so `c₋ R₊ = c₊ R₋` for their top coefficients.
* Eliminating `Xp` gives a square identity `(…)² = P Yp Ξ²` (`xi_identity`), where the square roots
  `sα', sβ'` of `α', β'` enter through the factor `sα' + sβ' X`.
Here `P, Xp, Yp, H, G, L, M, W` are the pullbacks of `xA, x3, y3, lA, mA, l3, m3, c0`. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

theorem natDegree_le_nine_of_coeff {p : F[X]} (h : p.natDegree ≤ 10) (h10 : p.coeff 10 = 0) :
    p.natDegree ≤ 9 := by
  by_contra h9
  have he : p.natDegree = 10 := by omega
  have hlc : p.leadingCoeff = 0 := by rw [leadingCoeff, he, h10]
  rw [leadingCoeff_eq_zero.mp hlc, natDegree_zero] at he
  omega

theorem ten_roots {τ : Fin 10 → F} (hτ : Function.Injective τ) (p : F[X])
    (hp : p.natDegree < 10) (hz : ∀ t, p.eval (τ t) = 0) : p = 0 :=
  poly_zero_of_roots p Finset.univ τ (fun _ _ _ _ h => hτ h) (fun t _ => hz t) (by simpa using hp)

theorem pull_coeff (σ : Fin 4 → F[X]) (u : Vec 4 F) (j : ℕ) :
    (pull σ u).coeff j = dot u (fun k => (σ k).coeff j) := by
  simp [pull, dot, coeff_C_mul]

namespace CuspCore

variable (D : CuspCore F)

/-- The minus split residual along a curve. -/
noncomputable def resM (σ : Fin 4 → F[X]) : F[X] :=
  pull σ D.xA * pull σ D.m3 ^ 2 + pull σ D.y3 * pull σ D.mA ^ 2

theorem resM_eval [CharP F 2] {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) {t : Fin 10} (ht : t ∈ S) (hμ : μ t ≠ 0) :
    (D.resM σ).eval (s t) = 0 := by
  have e := D.splitM t
  rw [D.dot_onCurve h _ ht, D.dot_onCurve h _ ht, D.dot_onCurve h _ ht,
    D.dot_onCurve h _ ht] at e
  have h3 : μ t ^ 3 * (D.resM σ).eval (s t) = 0 := by
    simp only [resM, eval_add, eval_mul, eval_pow]
    linear_combination e + μ t ^ 3 * (pull σ D.y3).eval (s t) *
      (pull σ D.mA).eval (s t) ^ 2 * two_eq_zero_field (F := F)
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hμ)

variable [CharP F 2]

theorem rho_P_deg : (pull D.rho D.xA).natDegree ≤ 2 := by
  apply natDegree_le_of_X_pow_mul (n := 2)
  rw [← D.pull_rho_xB]; exact pull_natDegree_le D.rho_natDegree _

theorem rho_H_deg : (pull D.rho D.lA).natDegree ≤ 3 := by
  apply natDegree_le_of_X_mul
  rw [← D.pull_rho_lB]; exact pull_natDegree_le D.rho_natDegree _

theorem rho_G_deg : (pull D.rho D.mA).natDegree ≤ 3 := by
  apply natDegree_le_of_X_mul
  rw [← D.pull_rho_mB]; exact pull_natDegree_le D.rho_natDegree _

theorem resP_deg : (D.resP D.rho).natDegree ≤ 10 := by
  unfold resP
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le_of_le D.rho_P_deg
      (natDegree_pow_le_of_le 2 (pull_natDegree_le D.rho_natDegree _))).trans (by norm_num)
  · exact (natDegree_mul_le_of_le (pull_natDegree_le D.rho_natDegree _)
      (natDegree_pow_le_of_le 2 D.rho_H_deg)).trans (by norm_num)

theorem resM_deg : (D.resM D.rho).natDegree ≤ 10 := by
  unfold resM
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le_of_le D.rho_P_deg
      (natDegree_pow_le_of_le 2 (pull_natDegree_le D.rho_natDegree _))).trans (by norm_num)
  · exact (natDegree_mul_le_of_le (pull_natDegree_le D.rho_natDegree _)
      (natDegree_pow_le_of_le 2 D.rho_G_deg)).trans (by norm_num)

/-- The Hodge quadric along `ρ`. -/
theorem hodge_rho (hρ : ¬ D.Coincident) :
    (C D.α + C D.β * X ^ 2) * pull D.rho D.xA * pull D.rho D.y3 +
      pull D.rho D.x3 * ((C D.α' + C D.β' * X ^ 2) * pull D.rho D.xA) + pull D.rho D.c0 ^ 2 = 0 := by
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  apply ten_roots (D.tau_injective hρ)
  · have h1 := pull_natDegree_le D.rho_natDegree D.y3
    have h2 := pull_natDegree_le D.rho_natDegree D.x3
    have h3 := pull_natDegree_le D.rho_natDegree D.c0
    have h4 := D.rho_P_deg
    have h0 : (C D.α + C D.β * X ^ 2 : F[X]).natDegree ≤ 2 := by compute_degree
    have h0' : (C D.α' + C D.β' * X ^ 2 : F[X]).natDegree ≤ 2 := by compute_degree
    have : ((C D.α + C D.β * X ^ 2) * pull D.rho D.xA * pull D.rho D.y3 +
        pull D.rho D.x3 * ((C D.α' + C D.β' * X ^ 2) * pull D.rho D.xA) +
        pull D.rho D.c0 ^ 2).natDegree ≤ 8 := by
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h0 h4) h1).trans (by norm_num)
        · exact (natDegree_mul_le_of_le h2 (natDegree_mul_le_of_le h0' h4)).trans (by norm_num)
      · exact (natDegree_pow_le_of_le 2 h3).trans (by norm_num)
    omega
  · intro t
    have ht := Finset.mem_univ t
    have e := D.hodge t
    simp only [D.dot_onCurve hon _ ht, D.pull_rho_xB] at e
    have : μ t ^ 2 * ((C D.α + C D.β * X ^ 2) * pull D.rho D.xA * pull D.rho D.y3 +
        pull D.rho D.x3 * ((C D.α' + C D.β' * X ^ 2) * pull D.rho D.xA) +
        pull D.rho D.c0 ^ 2).eval (D.τ t) = 0 := by
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at e ⊢
      linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (hμ t))

/-- The two residuals are proportional. -/
theorem res_prop (hρ : ¬ D.Coincident) :
    C ((D.resM D.rho).coeff 10) * D.resP D.rho = C ((D.resP D.rho).coeff 10) * D.resM D.rho := by
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  rw [← sub_eq_zero]
  apply ten_roots (D.tau_injective hρ)
  · have h1 : (C ((D.resM D.rho).coeff 10) * D.resP D.rho -
        C ((D.resP D.rho).coeff 10) * D.resM D.rho).natDegree ≤ 10 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans D.resP_deg)
        ((natDegree_C_mul_le _ _).trans D.resM_deg))
    have := natDegree_le_nine_of_coeff h1 (by simp [coeff_C_mul]; ring)
    omega
  · intro t
    simp [D.resP_eval hon (Finset.mem_univ t) (hμ t), D.resM_eval hon (Finset.mem_univ t) (hμ t)]

theorem resP_top_ne (hρ : ¬ D.Coincident) : (D.resP D.rho).coeff 10 ≠ 0 := by
  intro h0
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  have hR : D.resP D.rho = 0 := by
    apply ten_roots (D.tau_injective hρ)
    · have := natDegree_le_nine_of_coeff D.resP_deg h0; omega
    · exact fun t => D.resP_eval hon (Finset.mem_univ t) (hμ t)
  have hH : pull D.rho D.lA ≠ 0 := fun h => D.lA_ne_zero (D.form_zero hon (by simp) h)
  have hP : pull D.rho D.xA ≠ 0 := fun h => D.xA_ne_zero (D.form_zero hon (by simp) h)
  exact D.conic_false hon D.pull_rho_xB hP D.rho_P_deg
    (pull_natDegree_le D.rho_natDegree _) (D.deriv_of_split D.rho hH hR)

/-- The eliminated identity. -/
theorem xi_identity (hρ : ¬ D.Coincident) (sp sm sa sb sa2 sb2 : F)
    (hsp : sp ^ 2 = (D.resP D.rho).coeff 10) (hsm : sm ^ 2 = (D.resM D.rho).coeff 10)
    (hsa : sa ^ 2 = D.α) (hsb : sb ^ 2 = D.β) (hsa2 : sa2 ^ 2 = D.α') (hsb2 : sb2 ^ 2 = D.β') :
    ((C sa2 + C sb2 * X) * pull D.rho D.xA * (C sm * pull D.rho D.l3 + C sp * pull D.rho D.m3) +
        C sm * pull D.rho D.lA * pull D.rho D.c0) ^ 2 =
      pull D.rho D.xA * pull D.rho D.y3 *
        (C sp * (C sa2 + C sb2 * X) * pull D.rho D.mA +
          C sm * (C sa + C sb * X) * pull D.rho D.lA) ^ 2 := by
  have hR := D.res_prop hρ
  have hQ := D.hodge_rho hρ
  rw [← hsp, ← hsm, C_pow, C_pow] at hR
  rw [← hsa, ← hsb, ← hsa2, ← hsb2, C_pow, C_pow, C_pow, C_pow] at hQ
  unfold resP resM at hR
  set P := pull D.rho D.xA
  set L := pull D.rho D.l3
  set M := pull D.rho D.m3
  set Xp := pull D.rho D.x3
  set Yp := pull D.rho D.y3
  set G := pull D.rho D.mA
  set H := pull D.rho D.lA
  set W := pull D.rho D.c0
  linear_combination (C sa2 + C sb2 * X) ^ 2 * P * hR + (C sm) ^ 2 * H ^ 2 * hQ +
    (-G*H*P*Yp*(C sa)*(C sa2)*(C sm)*(C sp) - G*H*P*Yp*(C sa)*(C sb2)*(C sm)*(C sp)*(X) - G*H*P*Yp*(C sa2)*(C sb)*(C sm)*(C sp)*(X) - G*H*P*Yp*(C sb)*(C sb2)*(C sm)*(C sp)*(X)^2 - H^2*P*Xp*(C sa2)^2*(C sm)^2 - H^2*P*Xp*(C sa2)*(C sb2)*(C sm)^2*(X) - H^2*P*Xp*(C sb2)^2*(C sm)^2*(X)^2 - H^2*P*Yp*(C sa)^2*(C sm)^2 - H^2*P*Yp*(C sa)*(C sb)*(C sm)^2*(X) - H^2*P*Yp*(C sb)^2*(C sm)^2*(X)^2 + H*L*P*W*(C sa2)*(C sm)^2 + H*L*P*W*(C sb2)*(C sm)^2*(X) + H*M*P*W*(C sa2)*(C sm)*(C sp) + H*M*P*W*(C sb2)*(C sm)*(C sp)*(X) + L*M*P^2*(C sa2)^2*(C sm)*(C sp) + 2*L*M*P^2*(C sa2)*(C sb2)*(C sm)*(C sp)*(X) + L*M*P^2*(C sb2)^2*(C sm)*(C sp)*(X)^2 + M^2*P^2*(C sa2)^2*(C sp)^2 + 2*M^2*P^2*(C sa2)*(C sb2)*(C sp)^2*(X) + M^2*P^2*(C sb2)^2*(C sp)^2*(X)^2) * two_eq_zero_poly (F := F)

end CuspCore

end OctonionRank
