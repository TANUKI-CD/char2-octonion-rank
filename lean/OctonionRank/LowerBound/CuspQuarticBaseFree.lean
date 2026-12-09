import OctonionRank.LowerBound.CuspQuarticBase

/-! Quotient tools for the base-point analysis: dividing the coordinates of `ρ` by a common monic
factor, and excluding curves of degree at most two or zero that carry too many labels.  The
base-point-free conclusion itself is proved in `CuspQuarticOnCurve`. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

namespace CuspCore

variable (D : CuspCore F)

/-- The quotient of the curve by a monic common divisor. -/
noncomputable def quo (g : F[X]) : Fin 4 → F[X] := fun k => D.rho k /ₘ g

theorem pull_quo {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) (u : Vec 4 F) :
    pull D.rho u = g * pull (D.quo g) u := by
  rw [← pull_mul]; congr 1; funext k; exact D.div_curve hg hdvd k

theorem quo_natDegree {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) (k : Fin 4) :
    (D.quo g k).natDegree ≤ 4 - g.natDegree := by
  by_cases h0 : D.quo g k = 0
  · simp [h0]
  · have h := D.rho_natDegree k
    rw [D.div_curve hg hdvd k] at h
    change (g * D.quo g k).natDegree ≤ 4 at h
    rw [natDegree_mul hg.ne_zero h0] at h
    omega

theorem quo_xB [CharP F 2] {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) :
    pull (D.quo g) D.xB = X ^ 2 * pull (D.quo g) D.xA := by
  have h := D.pull_rho_xB
  rw [D.pull_quo hg hdvd, D.pull_quo hg hdvd] at h
  apply mul_left_cancel₀ hg.ne_zero
  rw [h]; ring

theorem quo_lB [CharP F 2] {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) :
    pull (D.quo g) D.lB = X * pull (D.quo g) D.lA := by
  have h := D.pull_rho_lB
  rw [D.pull_quo hg hdvd, D.pull_quo hg hdvd] at h
  apply mul_left_cancel₀ hg.ne_zero
  rw [h]; ring

theorem vev_quo {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) (a : F) :
    vev D.rho a = g.eval a • vev (D.quo g) a := by
  funext k
  simp only [vev, Pi.smul_apply, smul_eq_mul]
  rw [D.div_curve hg hdvd k, eval_mul]
  rfl

/-- Labels off the base points lie on the quotient curve. -/
theorem onCurve_quo {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) (G : Finset (Fin 10))
    (hG : ∀ t ∈ G, vev D.rho (D.τ t) ≠ 0) :
    ∃ μ : Fin 10 → F, (∀ t ∈ G, μ t ≠ 0) ∧ D.OnCurve (D.quo g) G μ D.τ := by
  classical
  have h : ∀ t ∈ G, ∃ μ : F, μ ≠ 0 ∧ D.r t = μ • vev (D.quo g) (D.τ t) := by
    intro t ht
    obtain ⟨μ, hμ, hr⟩ := D.label_on_curve t (hG t ht)
    have hgt : g.eval (D.τ t) ≠ 0 := by
      intro h0; apply hG t ht; rw [D.vev_quo hg hdvd, h0, zero_smul]
    exact ⟨μ * g.eval (D.τ t), mul_ne_zero hμ hgt, by rw [hr, D.vev_quo hg hdvd, smul_smul]⟩
  choose! μ hμ using h
  exact ⟨μ, fun t ht => (hμ t ht).1, fun t ht => (hμ t ht).2⟩

/-- Parameters of labels on the curve are distinct. -/
theorem injOn_of_onCurve {σ : Fin 4 → F[X]} {G : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ G μ s) (hμ : ∀ t ∈ G, μ t ≠ 0) : Set.InjOn s G := by
  intro t ht t' ht' hs
  by_contra htt
  apply D.not_prop htt (c := μ t / μ t')
  rw [h t ht, h t' ht', hs, smul_smul, div_mul_cancel₀ _ (hμ t' ht')]

/-- A curve of degree at most two carries at most three labels. -/
theorem low_false {σ : Fin 4 → F[X]} (hdeg : ∀ k, (σ k).natDegree ≤ 2) {G : Finset (Fin 10)}
    {μ s : Fin 10 → F} (h : D.OnCurve σ G μ s) (hG : 4 ≤ G.card) : False := by
  obtain ⟨l, hl, e0, e1, e2⟩ := exists_kill_three (fun k => (σ k).coeff 0)
    (fun k => (σ k).coeff 1) (fun k => (σ k).coeff 2)
  apply hl
  apply D.form_zero h hG
  ext j
  rw [coeff_zero]
  have hc : (pull σ l).coeff j = ∑ k, l k * (σ k).coeff j := by
    simp [pull, coeff_C_mul]
  rw [hc]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 2 < j by omega) with rfl | rfl | rfl | hj
  · exact e0
  · exact e1
  · exact e2
  · exact Finset.sum_eq_zero fun k _ => by
      rw [coeff_eq_zero_of_natDegree_lt ((hdeg k).trans_lt hj), mul_zero]

/-- A constant curve carries at most one label. -/
theorem const_false {σ : Fin 4 → F[X]} (hdeg : ∀ k, (σ k).natDegree ≤ 0) {G : Finset (Fin 10)}
    {μ s : Fin 10 → F} (h : D.OnCurve σ G μ s) (hμ : ∀ t ∈ G, μ t ≠ 0) (hG : 2 ≤ G.card) :
    False := by
  classical
  obtain ⟨t, ht, t', ht', htt⟩ := Finset.one_lt_card.mp hG
  apply D.not_prop htt (c := μ t / μ t')
  have hc : ∀ a b, vev σ a = vev σ b := fun a b => by
    funext k; simp only [vev]
    rw [eq_C_of_natDegree_le_zero (hdeg k)]; simp
  rw [h t ht, h t' ht', hc (s t) (s t'), smul_smul, div_mul_cancel₀ _ (hμ t' ht')]

/-- Two independent stacked roots at a parameter carrying three labels. -/
theorem sq_dvd_of_three [CharP F 2] (a : F) {S : Finset (Fin 10)} (hS : S.card = 3)
    (hSa : ∀ t ∈ S, D.τ t = a) (k : Fin 4) : (X - C a) ^ 2 ∣ D.rho k := by
  have h1 : ∀ t ∈ S, dot (D.c1 a) (D.r t) = 0 := fun t ht => by
    rw [← hSa t ht]; exact D.pair_c1 t
  have h2 : ∀ t ∈ S, dot (D.c2 a) (D.r t) = 0 := fun t ht => by
    rw [← hSa t ht]; exact D.pair_c2 t
  have h3 : ∀ t ∈ S, dot (D.c3 a) (D.r t) = 0 := fun t ht => by
    rw [← hSa t ht]; exact D.pair_c3 t
  obtain ⟨lam₂, hl₂⟩ := D.prop_of_kill3 (D.c1_ne_zero a) hS h1 h2
  obtain ⟨lam₃, hl₃⟩ := D.prop_of_kill3 (D.c1_ne_zero a) hS h1 h3
  have root2 : ∀ i, IsRoot (D.P2 i - C lam₂ * D.P1 i) a := fun i => by
    have := congrFun hl₂ i
    simp only [c1, c2, Pi.smul_apply, smul_eq_mul] at this
    simp [IsRoot, P1, P2]; linear_combination this
  have root3 : ∀ i, IsRoot (D.P3 i - C lam₃ * D.P1 i) a := fun i => by
    have := congrFun hl₃ i
    simp only [c1, c3, Pi.smul_apply, smul_eq_mul] at this
    simp [IsRoot, P1, P3]; linear_combination this
  have e2 : (fun i => D.P2 i - C lam₂ * D.P1 i) =
      fun i => (X - C a) * ((D.P2 i - C lam₂ * D.P1 i) /ₘ (X - C a)) :=
    funext fun i => ((mul_divByMonic_eq_iff_isRoot).mpr (root2 i)).symm
  have e3 : (fun i => D.P3 i - C lam₃ * D.P1 i) =
      fun i => (X - C a) * ((D.P3 i - C lam₃ * D.P1 i) /ₘ (X - C a)) :=
    funext fun i => ((mul_divByMonic_eq_iff_isRoot).mpr (root3 i)).symm
  have : D.rho k = (X - C a) ^ 2 * cross3 D.P1
      (fun i => (D.P2 i - C lam₂ * D.P1 i) /ₘ (X - C a))
      (fun i => (D.P3 i - C lam₃ * D.P1 i) /ₘ (X - C a)) k := by
    rw [rho, ← cross3_row_ops D.P1 D.P2 D.P3 (C lam₂) (C lam₃) k, e2, e3, cross3_smul23]
    ring
  rw [this]; exact dvd_mul_right _ _

end CuspCore

end OctonionRank
