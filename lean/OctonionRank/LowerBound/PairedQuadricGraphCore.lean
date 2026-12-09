import OctonionRank.LowerBound.PairedQuadricHomEval

/-! The graph lemma for two split equations of bidegrees `(3,1)` and `(1,3)` in affine
charts. If ten distinct common zeros satisfy the independence conditions coming from any four
independent columns (at most two on a ruling line, at most three on a plane section), then
the two cubic coefficients of the `(3,1)` equation are coprime and the ten zeros have
distinct first coordinates. The proof uses a resultant restricted to the graph. -/

namespace OctonionRank

open Polynomial Finset Classical

variable {F : Type*} [Field F]

theorem homEval_ne_zero_of_coprime [IsAlgClosed F] {n : ℕ} {γ a b : F[X]} (hγ : γ ≠ 0)
    (hγn : γ.natDegree ≤ n) (hcop : IsCoprime a b) (hnc : 1 ≤ a.natDegree ∨ 1 ≤ b.natDegree) :
    homEval n γ a b ≠ 0 := by
  classical
  intro h0
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : IsUnit b := isCoprime_zero_left.mp hcop
    rcases hnc with h | h
    · simp at h
    · rw [natDegree_eq_zero_of_isUnit hb] at h; omega
  let Pr := ∏ ρ ∈ γ.roots.toFinset, (b - C ρ * a)
  have hPr : Pr = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : Set.Finite {x | IsRoot a x} := Polynomial.finite_setOfPred_isRoot ha
    apply (hfin.infinite_compl).mono
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsRoot] at hx
    have hev := congrArg (eval x) h0
    rw [eval_homEval, eval_zero, homEvalF_of_ne hγn hx] at hev
    have hr : γ.eval (b.eval x / a.eval x) = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hx)
    have hmem : b.eval x / a.eval x ∈ γ.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hγ]; exact hr
    simp only [Set.mem_ofPred_eq, IsRoot, Pr, eval_prod]
    apply prod_eq_zero hmem
    simp only [eval_sub, eval_mul, eval_C]
    field_simp
    ring
  obtain ⟨ρ, -, hρ⟩ := prod_eq_zero_iff.mp hPr
  have hb : b = C ρ * a := sub_eq_zero.mp hρ
  have hu : IsUnit a := by
    rw [hb] at hcop
    obtain ⟨u, v, huv⟩ := hcop
    exact IsUnit.of_mul_eq_one (u + v * C ρ) (by rw [← huv]; ring)
  have h1 := natDegree_eq_zero_of_isUnit hu
  have h2 : b.natDegree = 0 := by
    rw [hb]; exact Nat.le_zero.mp ((natDegree_C_mul_le ρ a).trans h1.le)
  omega

/-- Data of a polynomial factored through the gcd: degrees and top coefficients. -/
theorem gcd_factor_data {P Q : F[X]} {n : ℕ} (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (htop : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0) :
    let g := GCDMonoid.gcd P Q
    g ≠ 0 ∧ P = g * (P / g) ∧ Q = g * (Q / g) ∧ IsCoprime (P / g) (Q / g) ∧
      g.natDegree ≤ n ∧ (P / g).natDegree ≤ n - g.natDegree ∧ (Q / g).natDegree ≤ n - g.natDegree ∧
      ((P / g).coeff (n - g.natDegree) ≠ 0 ∨ (Q / g).coeff (n - g.natDegree) ≠ 0) := by
  intro g
  have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
    rcases htop with h | h
    · left; rintro rfl; simp at h
    · right; rintro rfl; simp at h
  have hg : g ≠ 0 := by
    intro h0
    rcases hPQ with h | h
    · exact h ((gcd_eq_zero_iff P Q).mp h0).1
    · exact h ((gcd_eq_zero_iff P Q).mp h0).2
  have eP : P = g * (P / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)).symm
  have eQ : Q = g * (Q / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)).symm
  have hcop := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  have hdeg (R : F[X]) (hR : R.natDegree ≤ n) (eR : R = g * (R / g)) :
      g.natDegree ≤ n ∨ R = 0 := by
    by_cases h0 : R = 0
    · exact Or.inr h0
    · left
      have hq : R / g ≠ 0 := by intro h; rw [h, mul_zero] at eR; exact h0 eR
      have := natDegree_mul hg hq
      rw [← eR] at this; omega
  have hgn : g.natDegree ≤ n := by
    rcases hPQ with h | h
    · exact (hdeg P hP eP).resolve_right h
    · exact (hdeg Q hQ eQ).resolve_right h
  have hq (R : F[X]) (hR : R.natDegree ≤ n) (eR : R = g * (R / g)) :
      (R / g).natDegree ≤ n - g.natDegree := by
    by_cases h0 : R / g = 0
    · rw [h0]; simp
    · have := natDegree_mul hg h0
      rw [← eR] at this; omega
  have htop' (R : F[X]) (hR : R.natDegree ≤ n) (eR : R = g * (R / g)) (hc : R.coeff n ≠ 0) :
      (R / g).coeff (n - g.natDegree) ≠ 0 := by
    intro h0
    apply hc
    rw [eR]
    have e : n = g.natDegree + (n - g.natDegree) := by omega
    rw [e, coeff_mul_add_eq_of_natDegree_le le_rfl (hq R hR eR), h0, mul_zero]
  refine ⟨hg, eP, eQ, hcop, hgn, hq P hP eP, hq Q hQ eQ, ?_⟩
  rcases htop with h | h
  · exact Or.inl (htop' P hP eP h)
  · exact Or.inr (htop' Q hQ eQ h)

/-- A set of nodes lying on roots of a nonzero polynomial with at most two nodes per root. -/
theorem card_le_two_mul_roots {ι : Type*} [Fintype ι] (x : ι → F) (h : F[X])
    (hh : h ≠ 0) (hV : ∀ c : F, (univ.filter fun t => x t = c).card ≤ 2) :
    (univ.filter fun t => h.eval (x t) = 0).card ≤ 2 * h.natDegree := by
  classical
  have hsub : (univ.filter fun t => h.eval (x t) = 0) ⊆
      h.roots.toFinset.biUnion fun c => univ.filter fun t => x t = c := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    simp only [mem_biUnion, Multiset.mem_toFinset, mem_roots hh, IsRoot, mem_filter, mem_univ,
      true_and]
    exact ⟨x t, ht, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ c ∈ h.roots.toFinset, (univ.filter fun t => x t = c).card := card_biUnion_le
    _ ≤ ∑ c ∈ h.roots.toFinset, 2 := sum_le_sum fun c _ => hV c
    _ = 2 * h.roots.toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * h.natDegree := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans (card_roots' h)

/-- The graph lemma. -/
theorem graph_core [CharP F 2] [IsAlgClosed F] {Φ₀ Φ₁ Ψ₀ Ψ₁ : F[X]}
    (hΦ₀ : Φ₀.natDegree ≤ 3) (hΦ₁ : Φ₁.natDegree ≤ 3) (hΨ₀ : Ψ₀.natDegree ≤ 3)
    (hΨ₁ : Ψ₁.natDegree ≤ 3) (hC₂ : Φ₀.coeff 3 ≠ 0 ∨ Φ₁.coeff 3 ≠ 0)
    (hC₃ : Ψ₀.coeff 3 ≠ 0 ∨ Ψ₁.coeff 3 ≠ 0) (x y : Fin 10 → F)
    (hf : ∀ t, Φ₀.eval (x t) + y t * Φ₁.eval (x t) = 0)
    (hg : ∀ t, Ψ₀.eval (y t) + x t * Ψ₁.eval (y t) = 0)
    (hdist : ∀ t s, x t = x s → y t = y s → t = s)
    (hV : ∀ c : F, (univ.filter fun t => x t = c).card ≤ 2)
    (hH : ∀ c : F, (univ.filter fun t => y t = c).card ≤ 2)
    (hPl : ∀ a b c d : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      (univ.filter fun t => a + b * x t + c * y t + d * (x t * y t) = 0).card ≤ 3) :
    IsCoprime Φ₀ Φ₁ ∧ Function.Injective x := by
  obtain ⟨hh0, eΦ₀, eΦ₁, hcop, hhn, hd₀, hd₁, htop⟩ := gcd_factor_data hΦ₀ hΦ₁ hC₂
  set h := GCDMonoid.gcd Φ₀ Φ₁ with hhdef
  set A₀ := Φ₀ / h
  set A₁ := Φ₁ / h
  set Sh := univ.filter fun t => h.eval (x t) = 0
  set Sg := univ.filter fun t => ¬ h.eval (x t) = 0
  have hcard : Sh.card + Sg.card = 10 := by
    rw [card_filter_add_card_filter_not]; simp
  have hSh : Sh.card ≤ 2 * h.natDegree := card_le_two_mul_roots x h hh0 hV
  have hfg : ∀ t ∈ Sg, A₀.eval (x t) + y t * A₁.eval (x t) = 0 := by
    intro t ht
    have hne : h.eval (x t) ≠ 0 := (mem_filter.mp ht).2
    have h1 := hf t
    rw [eΦ₀, eΦ₁, eval_mul, eval_mul] at h1
    have : h.eval (x t) * (A₀.eval (x t) + y t * A₁.eval (x t)) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left hne
  have hnz : ∀ z : F, A₁.eval z ≠ 0 ∨ A₀.eval z ≠ 0 := by
    intro z
    by_contra hc
    push Not at hc
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (eval z) huv
    simp [hc.1, hc.2] at this
  have hA₁ : ∀ t ∈ Sg, A₁.eval (x t) ≠ 0 := by
    intro t ht h1
    have h0 : A₀.eval (x t) = 0 := by
      have := hfg t ht; rw [h1, mul_zero, add_zero] at this; exact this
    rcases hnz (x t) with h' | h'
    · exact h' h1
    · exact h' h0
  have hy : ∀ t ∈ Sg, y t = A₀.eval (x t) / A₁.eval (x t) := by
    intro t ht
    rw [eq_div_iff (hA₁ t ht)]
    linear_combination (norm := char2_ring) hfg t ht
  have hinj : ∀ t ∈ Sg, ∀ s ∈ Sg, x t = x s → t = s := fun t ht s hs hx =>
    hdist t s hx (by rw [hy t ht, hy s hs, hx])
  set R := homEval 3 Ψ₀ A₁ A₀ + X * homEval 3 Ψ₁ A₁ A₀ with hRdef
  have hRdeg : R.natDegree ≤ 1 + 3 * (3 - h.natDegree) := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_homEval_le Ψ₀ hd₁ hd₀).trans (by omega)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      exact Nat.add_le_add_left (natDegree_homEval_le Ψ₁ hd₁ hd₀) 1
  have hRroot : ∀ t ∈ Sg, R.eval (x t) = 0 := by
    intro t ht
    simp only [hRdef, eval_add, eval_mul, eval_X, eval_homEval]
    rw [homEvalF_of_ne hΨ₀ (hA₁ t ht), homEvalF_of_ne hΨ₁ (hA₁ t ht), ← hy t ht]
    linear_combination (A₁.eval (x t)) ^ 3 * hg t
  by_cases hR : R = 0
  · exfalso
    by_cases hd : 2 ≤ 3 - h.natDegree
    · obtain ⟨hγ0, eΨ₀, eΨ₁, hcopΨ, hγn, hdB₀, hdB₁, htopΨ⟩ := gcd_factor_data hΨ₀ hΨ₁ hC₃
      set γ := GCDMonoid.gcd Ψ₀ Ψ₁
      set B₀ := Ψ₀ / γ
      set B₁ := Ψ₁ / γ
      have e3 : 3 = γ.natDegree + (3 - γ.natDegree) := by omega
      have hsplit (B : F[X]) (Ψ : F[X]) (eΨ : Ψ = γ * B) (hB : B.natDegree ≤ 3 - γ.natDegree) :
          homEval 3 Ψ A₁ A₀ = homEval γ.natDegree γ A₁ A₀ * homEval (3 - γ.natDegree) B A₁ A₀ := by
        rw [eΨ]
        conv_lhs => rw [e3]
        exact homEval_mul le_rfl hB A₁ A₀
      set Ah := homEval (3 - γ.natDegree) B₀ A₁ A₀
      set Bh := homEval (3 - γ.natDegree) B₁ A₁ A₀
      have hdeg1 : 1 ≤ A₁.natDegree ∨ 1 ≤ A₀.natDegree := by
        rcases htop with h' | h'
        · right; exact le_trans (by omega) (le_natDegree_of_ne_zero h')
        · left; exact le_trans (by omega) (le_natDegree_of_ne_zero h')
      have hγne : homEval γ.natDegree γ A₁ A₀ ≠ 0 :=
        homEval_ne_zero_of_coprime hγ0 le_rfl hcop.symm hdeg1
      have hR' : Ah + X * Bh = 0 := by
        have : R = homEval γ.natDegree γ A₁ A₀ * (Ah + X * Bh) := by
          rw [hRdef, hsplit B₀ Ψ₀ eΨ₀ hdB₀, hsplit B₁ Ψ₁ eΨ₁ hdB₁]; ring
        rw [hR] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hγne
      have hAX : Ah = X * Bh := by
        have := eq_neg_of_add_eq_zero_left hR'
        rw [this, CharTwo.neg_eq]
      have hcommon : ∀ z : F, Ah.eval z = 0 → Bh.eval z = 0 → False := by
        intro z h1 h2
        rw [eval_homEval] at h1 h2
        exact homEvalF_common_zero hcopΨ hdB₀ hdB₁ htopΨ (hnz z) h1 h2
      have hBroot : ∀ z : F, Bh.eval z ≠ 0 := by
        intro z hz
        apply hcommon z _ hz
        rw [hAX, eval_mul, hz, mul_zero]
      have hBdeg : Bh.natDegree = 0 := by
        by_contra hne
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Bh (by
          rw [degree_eq_natDegree (fun h0 => hBroot 0 (by rw [h0, eval_zero]))]
          exact_mod_cast hne)
        exact hBroot z hz
      by_cases hn' : 3 - γ.natDegree = 0
      · have hA0 : Ah = C (B₀.coeff 0) := by simp only [Ah, hn', homEval_zero_deg]
        have hB0 : Bh = C (B₁.coeff 0) := by simp only [Bh, hn', homEval_zero_deg]
        have := congrArg (fun p => p.coeff 1) hAX
        simp only [hA0, hB0, coeff_C, coeff_X_mul] at this
        simp at this
        apply hBroot 0
        rw [hB0, eval_C, ← this]
      · set D := (3 - γ.natDegree) * (3 - h.natDegree)
        have hD : 2 ≤ D := by
          have : 1 ≤ 3 - γ.natDegree := by omega
          calc 2 ≤ 1 * 2 := by norm_num
            _ ≤ D := Nat.mul_le_mul this hd
        have hcB : Bh.coeff D = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hcA : Ah.coeff D = 0 := by
          rw [hAX]
          obtain ⟨D', hD'⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
          rw [hD', coeff_X_mul]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [coeff_homEval B₀ hd₁ hd₀] at hcA
        rw [coeff_homEval B₁ hd₁ hd₀] at hcB
        exact homEvalF_common_zero hcopΨ hdB₀ hdB₁ htopΨ htop.symm hcA hcB
    · push Not at hd
      by_cases hd0 : 3 - h.natDegree = 0
      · -- constant graph: a horizontal line
        have hA₀c : A₀ = C (A₀.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
        have hA₁c : A₁ = C (A₁.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
        have hSg : Sg.card ≤ 2 := by
          refine le_trans (card_le_card ?_) (hH (A₀.coeff 0 / A₁.coeff 0))
          intro t ht
          simp only [mem_filter, mem_univ, true_and]
          rw [hy t ht, hA₀c, hA₁c]; simp
        omega
      · have hA₀l := eq_X_add_C_of_natDegree_le_one (show A₀.natDegree ≤ 1 by omega)
        have hA₁l := eq_X_add_C_of_natDegree_le_one (show A₁.natDegree ≤ 1 by omega)
        have hd1 : 3 - h.natDegree = 1 := by omega
        have hne : A₀.coeff 0 ≠ 0 ∨ A₀.coeff 1 ≠ 0 ∨ A₁.coeff 0 ≠ 0 ∨ A₁.coeff 1 ≠ 0 := by
          rw [hd1] at htop
          rcases htop with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inr h'))
        have hSg : Sg.card ≤ 3 := by
          refine le_trans (card_le_card ?_) (hPl _ _ _ _ hne)
          intro t ht
          simp only [mem_filter, mem_univ, true_and]
          have := hfg t ht
          rw [hA₀l, hA₁l] at this
          simp only [eval_add, eval_mul, eval_C, eval_X] at this
          linear_combination this
        omega
  · have hSg : Sg.card ≤ 1 + 3 * (3 - h.natDegree) := by
      by_contra hlt
      push Not at hlt
      apply hR
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R (Sg.image x)
      · intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        exact hRroot t ht
      · rw [card_image_of_injOn (fun t ht s hs hx => hinj t ht s hs hx)]
        omega
    have he : h.natDegree = 0 := by omega
    have hunit : IsUnit h := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hh0, he]; rfl
    refine ⟨?_, ?_⟩
    · rw [eΦ₀, eΦ₁, isCoprime_mul_unit_left hunit]; exact hcop
    · have hall : ∀ t, t ∈ Sg := by
        intro t
        simp only [Sg, mem_filter, mem_univ, true_and]
        rw [eq_C_of_natDegree_eq_zero he, eval_C]
        intro h0
        apply hh0
        rw [eq_C_of_natDegree_eq_zero he, h0, C_0]
      intro t s hx
      exact hinj t (hall t) s (hall s) hx

end OctonionRank
