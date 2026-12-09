import OctonionRank.LowerBound.CuspQuarticBaseFree

/-! Outside the coincident-scroll case, no label parameter is a base point of `ρ`; `ρ` has no
base point at all and has degree exactly four; all labels lie on `ρ` at distinct parameters. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

namespace CuspCore

variable (D : CuspCore F)

theorem exists_rho_ne (hρ : ¬ D.Coincident) : ∃ k, D.rho k ≠ 0 := by
  unfold Coincident at hρ
  push Not at hρ
  obtain ⟨a, ha⟩ := hρ
  rw [← D.vev_rho] at ha
  obtain ⟨k, hk⟩ : ∃ k, vev D.rho a k ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  refine ⟨k, fun h0 => hk ?_⟩
  simp [vev, h0]

theorem labels_off_base [CharP F 2] (hρ : ¬ D.Coincident) : ∀ t, vev D.rho (D.τ t) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀⟩ := hcon
  set B := Finset.univ.filter (fun t => vev D.rho (D.τ t) = 0) with hBdef
  have ht₀B : t₀ ∈ B := by simp [hBdef, ht₀]
  set V := B.image D.τ with hVdef
  have hVne : V.Nonempty := ⟨D.τ t₀, Finset.mem_image_of_mem _ ht₀B⟩
  let S : F → Finset (Fin 10) := fun a => Finset.univ.filter (fun t => D.τ t = a)
  have hVroot : ∀ a ∈ V, vev D.rho a = 0 := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp ht).2
  have hS3 : ∀ a, (S a).card ≤ 3 := by
    intro a
    by_contra h4
    apply D.kill_four (D.c1_ne_zero a) (S := S a) (by omega)
    intro t ht
    have : D.τ t = a := (Finset.mem_filter.mp ht).2
    rw [← this]; exact D.pair_c1 t
  let m : F → ℕ := fun a => if (S a).card = 3 then 2 else 1
  have hm1 : ∀ a, 1 ≤ m a := fun a => by dsimp only [m]; split_ifs <;> omega
  have hSm : ∀ a, (S a).card ≤ 2 * m a := fun a => by
    have := hS3 a; dsimp only [m]; split_ifs <;> omega
  have hdvd_a : ∀ a ∈ V, ∀ k, (X - C a) ^ (m a) ∣ D.rho k := by
    intro a ha k
    dsimp only [m]
    split_ifs with h3
    · exact D.sq_dvd_of_three a h3 (fun t ht => (Finset.mem_filter.mp ht).2) k
    · rw [pow_one, dvd_iff_isRoot]
      have := congrFun (hVroot a ha) k
      simpa [vev] using this
  set g := ∏ a ∈ V, (X - C a) ^ (m a) with hgdef
  have hg : g.Monic := monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _
  have hdvd : ∀ k, g ∣ D.rho k := by
    intro k
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
    · exact fun a ha => hdvd_a a ha k
  have hN : g.natDegree = ∑ a ∈ V, m a := by
    rw [hgdef, natDegree_prod_of_monic _ _ fun a _ => (monic_X_sub_C a).pow _]
    simp [natDegree_pow]
  have hN1 : 1 ≤ g.natDegree := by
    rw [hN]
    obtain ⟨a, ha⟩ := hVne
    exact (hm1 a).trans (Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) ha)
  have hN4 : g.natDegree ≤ 4 := by
    obtain ⟨k, hk⟩ := D.exists_rho_ne hρ
    exact (natDegree_le_of_dvd (hdvd k) hk).trans (D.rho_natDegree k)
  have hBcard : B.card ≤ 2 * g.natDegree := by
    rw [Finset.card_eq_sum_card_image D.τ B, hN, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    refine (Finset.card_le_card ?_).trans (hSm a)
    intro t ht
    simp only [Finset.mem_filter] at ht
    simp [S, ht.2]
  set G := Finset.univ.filter (fun t => vev D.rho (D.τ t) ≠ 0) with hGdef
  have hGcard : G.card + B.card = 10 := by
    rw [hGdef, hBdef, add_comm, Finset.card_filter_add_card_filter_not]; simp
  obtain ⟨μ, hμ, hon⟩ := D.onCurve_quo hg hdvd G (fun t ht => (Finset.mem_filter.mp ht).2)
  have hdeg := D.quo_natDegree hg hdvd
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 ∨ g.natDegree = 4 by omega)
    with h1 | h2 | h3 | h4
  · exact D.cubic_false (fun k => by have := hdeg k; omega) (D.quo_xB hg hdvd) (D.quo_lB hg hdvd)
      hon hμ (D.injOn_of_onCurve hon hμ) (by omega)
  · exact D.low_false (fun k => by have := hdeg k; omega) hon (by omega)
  · exact D.low_false (fun k => by have := hdeg k; omega) hon (by omega)
  · exact D.const_false (fun k => by have := hdeg k; omega) hon hμ (by omega)

/-- All labels lie on `ρ`. -/
theorem all_on_curve [CharP F 2] (hρ : ¬ D.Coincident) :
    ∃ μ : Fin 10 → F, (∀ t, μ t ≠ 0) ∧ D.OnCurve D.rho Finset.univ μ D.τ := by
  have h := fun t => D.label_on_curve t (D.labels_off_base hρ t)
  choose μ hμ using h
  exact ⟨μ, fun t => (hμ t).1, fun t _ => (hμ t).2⟩

theorem tau_injective [CharP F 2] (hρ : ¬ D.Coincident) : Function.Injective D.τ := by
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  intro t t' h
  exact D.injOn_of_onCurve hon (fun t _ => hμ t) (by simp) (by simp) h

/-- `ρ` has no base point and degree exactly four. -/
theorem rho_basefree [CharP F 2] (hρ : ¬ D.Coincident) :
    (∀ a, vev D.rho a ≠ 0) ∧ ∃ k, (D.rho k).coeff 4 ≠ 0 := by
  classical
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  have hinj := D.tau_injective hρ
  constructor
  · intro a ha
    have hg : (X - C a).Monic := monic_X_sub_C a
    have hdvd : ∀ k, (X - C a) ∣ D.rho k := fun k => by
      rw [dvd_iff_isRoot]; have := congrFun ha k; simpa [vev] using this
    obtain ⟨μ', hμ', hon'⟩ := D.onCurve_quo hg hdvd Finset.univ
      (fun t _ => D.labels_off_base hρ t)
    have hdeg := D.quo_natDegree hg hdvd
    rw [natDegree_X_sub_C] at hdeg
    exact D.cubic_false (fun k => by have := hdeg k; omega) (D.quo_xB hg hdvd)
      (D.quo_lB hg hdvd) hon' hμ' (D.injOn_of_onCurve hon' hμ') (by simp)
  · by_contra h
    push Not at h
    have hdeg : ∀ k, (D.rho k).natDegree ≤ 3 := by
      intro k
      have h4 := D.rho_natDegree k
      by_contra h3
      have he : (D.rho k).natDegree = 4 := by omega
      have hlc : (D.rho k).leadingCoeff = 0 := by rw [leadingCoeff, he, h k]
      rw [leadingCoeff_eq_zero.mp hlc, natDegree_zero] at he
      omega
    exact D.cubic_false hdeg D.pull_rho_xB D.pull_rho_lB hon (fun t _ => hμ t)
      (fun t _ t' _ h => hinj h) (by simp)

end CuspCore

end OctonionRank
