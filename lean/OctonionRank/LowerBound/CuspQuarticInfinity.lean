import OctonionRank.LowerBound.CuspQuarticNormal

/-! A cusp at infinity.  If the two top coefficient vectors of a quartic curve are
proportional, `ρ₃ = κ ρ₄`, the Möbius substitution `τ = b + 1/z` (with `b` not a label
parameter) moves the cusp to `z = 0` and keeps all labels at finite nonzero parameters. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

/-- The curve after the substitution `τ = b + 1/z`, cleared of denominators. -/
noncomputable def mobius (b : F) (σ : Fin 4 → F[X]) : Fin 4 → F[X] := fun k =>
  ∑ j ∈ Finset.range 5, C ((σ k).coeff j) * (1 + C b * X) ^ j * X ^ (4 - j)

theorem mobius_natDegree (b : F) (σ : Fin 4 → F[X]) (k : Fin 4) :
    (mobius b σ k).natDegree ≤ 4 := by
  unfold mobius
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj4 : j ≤ 4 := by simp at hj; omega
  have h1 : ((1 + C b * X) ^ j).natDegree ≤ j := by
    refine (natDegree_pow_le).trans ?_
    have : (1 + C b * X).natDegree ≤ 1 := by compute_degree
    nlinarith
  calc (C ((σ k).coeff j) * (1 + C b * X) ^ j * X ^ (4 - j)).natDegree
      ≤ (C ((σ k).coeff j) * (1 + C b * X) ^ j).natDegree + (X ^ (4 - j) : F[X]).natDegree :=
        natDegree_mul_le
    _ ≤ j + (4 - j) := by
        gcongr
        · exact (natDegree_C_mul_le _ _).trans h1
        · simp
    _ = 4 := by omega

theorem mobius_eval (b : F) {σ : Fin 4 → F[X]} (hdeg : ∀ k, (σ k).natDegree ≤ 4) {z : F}
    (hz : z ≠ 0) (k : Fin 4) : (mobius b σ k).eval z = z ^ 4 * (σ k).eval (b + 1 / z) := by
  conv_rhs => rw [eval_eq_sum_range' (n := 5) (by have := hdeg k; omega)]
  simp only [mobius, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  field_simp
  ring

theorem mobius_eval_zero [CharP F 2] (b : F) (σ : Fin 4 → F[X]) (k : Fin 4) :
    (mobius b σ k).eval 0 = (σ k).coeff 4 := by
  simp [mobius, Finset.sum_range_succ]

theorem mobius_deriv_zero [CharP F 2] (b : F) (σ : Fin 4 → F[X]) (k : Fin 4) :
    (derivative (mobius b σ k)).eval 0 = (σ k).coeff 3 := by
  have h2 := two_eq_zero_field (F := F)
  have h4 : (4 : F) = 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this, h2, mul_zero]
  have h3 : (3 : F) = 1 := by
    have : (3 : F) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  simp [mobius, Finset.sum_range_succ, derivative_mul, derivative_pow, h2, h4, h3]

namespace CuspCore

variable (D : CuspCore F)

/-- The normal form from a cusp at infinity. -/
theorem normal_form_of_cusp_infty [CharP F 2] [Infinite F] {σ : Fin 4 → F[X]}
    (hdeg : ∀ k, (σ k).natDegree ≤ 4) {μ s : Fin 10 → F} (hμ : ∀ t, μ t ≠ 0)
    (h : D.OnCurve σ Finset.univ μ s) (hs : Function.Injective s) (κ : F)
    (hcusp : ∀ k, (σ k).coeff 3 = κ * (σ k).coeff 4) :
    ∃ (c : Fin 4 → Vec 4 F) (κ : F) (τ lam : Fin 10 → F),
      LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) (D.r t) = lam t * cuspCurve κ (τ t) k := by
  classical
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (Finset.univ.image s)
  have hsb : ∀ t, s t - b ≠ 0 := fun t h0 =>
    hb (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, (sub_eq_zero.mp h0)⟩)
  let s' : Fin 10 → F := fun t => 1 / (s t - b)
  let μ' : Fin 10 → F := fun t => μ t * (s t - b) ^ 4
  have hs'0 : ∀ t, s' t ≠ 0 := fun t => one_div_ne_zero (hsb t)
  have hon : D.OnCurve (mobius b σ) Finset.univ μ' s' := by
    intro t _
    rw [h t (Finset.mem_univ t)]
    funext k
    simp only [vev, Pi.smul_apply, smul_eq_mul, μ', s']
    rw [mobius_eval b hdeg (hs'0 t)]
    have : b + 1 / (1 / (s t - b)) = s t := by field_simp; ring
    rw [this]
    simp only [s']
    have := hsb t
    field_simp
  have hinj : Function.Injective s' := by
    intro t t' htt
    simp only [s', one_div, inv_inj] at htt
    exact hs (sub_left_injective htt)
  apply D.normal_form_of_cusp (mobius_natDegree b σ) (μ := μ') (s := s')
    (fun t => mul_ne_zero (hμ t) (pow_ne_zero _ (hsb t))) hon hinj 0 κ
  · funext k
    simp only [vev, Pi.smul_apply, smul_eq_mul]
    rw [mobius_deriv_zero, mobius_eval_zero, hcusp]
  · exact hs'0

end CuspCore

end OctonionRank
