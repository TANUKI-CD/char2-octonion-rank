import OctonionRank.LowerBound.ThirteenSingularFourPolar

/-! Two summands of a nine-term wedge decomposition cannot have complementary factor planes.
With respect to the dual basis of the four factors, the mixed blocks of all polar forms are
multiples of one block `B`. If `B = 0`, a pair of vectors annihilates every summand dyad.
Otherwise a linear functional built from `B` kills every dyad but not every alternating form. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The coefficient identity behind the mixed-block obstruction. -/
theorem mixed_certificate [CharP F 2] (a1 a2 a3 a4 b1 b2 b3 b4 u B13 B14 B23 B24 : F)
    (g1 : a1*b3 + a3*b1 = u*B13) (g2 : a1*b4 + a4*b1 = u*B14)
    (g3 : a2*b3 + a3*b2 = u*B23) (g4 : a2*b4 + a4*b2 = u*B24)
    (hm : a1*b2 + a2*b1 ≠ 0 ∨ a1*b3 + a3*b1 ≠ 0 ∨ a1*b4 + a4*b1 ≠ 0 ∨ a2*b3 + a3*b2 ≠ 0 ∨
      a2*b4 + a4*b2 ≠ 0 ∨ a3*b4 + a4*b3 ≠ 0) :
    B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2 = 0 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_charTwo
  rcases hm with h | h | h | h | h | h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a1*b2 + a2*b1) = 0 := by
      linear_combination (B14*a2*b2 + B24*a1*b2) * g1 + (B13*a2*b2 + B23*a1*b2) * g2 + (B14*a1*b2 + B24*a1*b1) * g3 + (B13*a1*b2 + B23*a1*b1) * g4 +
        (B13*B14*a2*b2*u + B13*B24*a1*b2*u - B13*a1*a2*b2*b4 + B14*B23*a1*b2*u - B14*a1*a2*b2*b3 + B23*B24*a1*b1*u - B23*a1*a4*b1*b2 - B24*a1*a3*b1*b2) * h2
    exact (mul_eq_zero.mp hT).resolve_right h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a1*b3 + a3*b1) = 0 := by
      linear_combination (B14*a3*b2 + B23*a1*b4 + B24*a1*b3) * g1 + (B13*a3*b2) * g2 + (B13*a1*b4) * g3 + (B13*a1*b3) * g4 +
        (B13*B14*a3*b2*u + B13*B23*a1*b4*u + B13*B24*a1*b3*u - B13*a1*a2*b3*b4 - B13*a1*a3*b2*b4) * h2
    exact (mul_eq_zero.mp hT).resolve_right h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a1*b4 + a4*b1) = 0 := by
      linear_combination (B14*a4*b2) * g1 + (B13*a4*b2 + B23*a1*b4 + B24*a1*b3) * g2 + (B14*a1*b4) * g3 + (B14*a1*b3) * g4 +
        (B13*B14*a4*b2*u + B14*B23*a1*b4*u + B14*B24*a1*b3*u - B14*a1*a2*b3*b4 - B14*a1*a4*b2*b3) * h2
    exact (mul_eq_zero.mp hT).resolve_right h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a2*b3 + a3*b2) = 0 := by
      linear_combination (B23*a4*b2) * g1 + (B23*a3*b2) * g2 + (B13*a4*b2 + B14*a3*b2 + B24*a1*b3) * g3 + (B23*a1*b3) * g4 +
        (B13*B23*a4*b2*u + B14*B23*a3*b2*u + B23*B24*a1*b3*u - B23*a1*a4*b2*b3 - B23*a3*a4*b1*b2) * h2
    exact (mul_eq_zero.mp hT).resolve_right h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a2*b4 + a4*b2) = 0 := by
      linear_combination (B24*a4*b2) * g1 + (B24*a3*b2) * g2 + (B24*a1*b4) * g3 + (B13*a4*b2 + B14*a3*b2 + B23*a1*b4) * g4 +
        (B13*B24*a4*b2*u + B14*B24*a3*b2*u + B23*B24*a1*b4*u - B24*a1*a3*b2*b4 - B24*a3*a4*b1*b2) * h2
    exact (mul_eq_zero.mp hT).resolve_right h
  · have hT : (B24*a1*b3 + B23*a1*b4 + B14*a3*b2 + B13*a4*b2) * (a3*b4 + a4*b3) = 0 := by
      linear_combination (B23*a4*b4 + B24*a4*b3) * g1 + (B23*a3*b4 + B24*a3*b3) * g2 + (B13*a4*b4 + B14*a3*b4) * g3 + (B13*a4*b3 + B14*a3*b3) * g4 +
        (B13*B23*a4*b4*u + B13*B24*a4*b3*u - B13*a2*a4*b3*b4 + B14*B23*a3*b4*u + B14*B24*a3*b3*u - B14*a2*a3*b3*b4 - B23*a3*a4*b1*b4 - B24*a3*a4*b1*b3) * h2
    exact (mul_eq_zero.mp hT).resolve_right h

theorem productPolar_symm (a b : Dual F (Vec 4 F)) (x y : Vec 4 F) :
    productPolar a b x y = productPolar a b y x := by
  simp only [productPolar]
  ring

theorem productPolar_self [CharP F 2] (a b : Dual F (Vec 4 F)) (x : Vec 4 F) :
    productPolar a b x x = 0 := by
  simp only [productPolar]
  linear_combination (a x * b x) * (two_eq_zero_of_charTwo (F := F))

theorem productPolar_pair_right (a b : Dual F (Vec 4 F)) (z y₀ y₁ : Vec 4 F) (t₀ t₁ : F) :
    productPolar a b z (t₀ • y₀ + t₁ • y₁) =
      t₀ * productPolar a b z y₀ + t₁ * productPolar a b z y₁ := by
  simp only [productPolar, map_add, map_smul, smul_eq_mul]
  ring

theorem productPolar_sum_left (a b : Dual F (Vec 4 F)) (c : Fin 4 → F) (v : Fin 4 → Vec 4 F)
    (y : Vec 4 F) :
    productPolar a b (∑ m, c m • v m) y = ∑ m, c m * productPolar a b (v m) y := by
  simp only [productPolar, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- A polar form vanishing against a dual family vanishes identically in that argument. -/
theorem productPolar_eq_zero_of_dual (f : Fin 4 → Dual F (Vec 4 F)) (v : Fin 4 → Vec 4 F)
    (hv : ∀ k m, f k (v m) = if k = m then 1 else 0) (a b : Dual F (Vec 4 F)) (y : Vec 4 F)
    (h : ∀ m, productPolar a b (v m) y = 0) (w : Vec 4 F) : productPolar a b w y = 0 := by
  rw [dual_vectors_expansion f v hv w, productPolar_sum_left]
  simp [h]

/-- Two independent forms have a nonzero `2 × 2` minor on a dual family. -/
theorem exists_minor_ne_zero [CharP F 2] (f : Fin 4 → Dual F (Vec 4 F)) (v : Fin 4 → Vec 4 F)
    (hv : ∀ k m, f k (v m) = if k = m then 1 else 0) {a b : Dual F (Vec 4 F)}
    (hab : LinearIndependent F ![a, b]) :
    a (v 0) * b (v 1) + a (v 1) * b (v 0) ≠ 0 ∨ a (v 0) * b (v 2) + a (v 2) * b (v 0) ≠ 0 ∨
      a (v 0) * b (v 3) + a (v 3) * b (v 0) ≠ 0 ∨ a (v 1) * b (v 2) + a (v 2) * b (v 1) ≠ 0 ∨
      a (v 1) * b (v 3) + a (v 3) * b (v 1) ≠ 0 ∨ a (v 2) * b (v 3) + a (v 3) * b (v 2) ≠ 0 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_charTwo
  by_contra hcon
  push Not at hcon
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hcon
  have hdiag (k : Fin 4) : a (v k) * b (v k) + a (v k) * b (v k) = 0 := by
    linear_combination (a (v k) * b (v k)) * h2
  have hall : ∀ k m, a (v k) * b (v m) + a (v m) * b (v k) = 0 := by
    intro k m
    fin_cases k <;> fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
        | exact hdiag _
        | linear_combination h01 | linear_combination h02 | linear_combination h03
        | linear_combination h12 | linear_combination h13 | linear_combination h23
  have ha0 : a ≠ 0 := by
    have := hab.ne_zero 0
    simpa using this
  by_cases hz : ∀ k, a (v k) = 0
  · apply ha0
    refine LinearMap.ext fun w => ?_
    rw [functional_expansion f v hv a w]
    simp [hz]
  · push Not at hz
    obtain ⟨k0, hk0⟩ := hz
    have hb : b = (b (v k0) / a (v k0)) • a := by
      refine LinearMap.ext fun w => ?_
      rw [functional_expansion f v hv b w, LinearMap.smul_apply, functional_expansion f v hv a w,
        smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have hm := hall k0 m
      field_simp
      linear_combination (f m w) * hm - (f m w * a (v m) * b (v k0)) * h2
    have := (LinearIndependent.pair_iff.mp hab) (b (v k0) / a (v k0)) (-1)
      (by rw [neg_one_smul, ← hb, add_neg_cancel])
    exact one_ne_zero (neg_eq_zero.mp this.2)

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

/-- Complementary planes whose polar forms all have zero mixed block are impossible, provided
the square summands vanish at a common nonzero vector of the first block. -/
theorem complementary_mixed_zero [CharP F 2] (hc : Fintype.card ι = 9) (i j : ι)
    (v : Fin 4 → Vec 4 F)
    (hv : ∀ k m, (![E.a i, E.b i, E.a j, E.b j] : Fin 4 → Dual F (Vec 4 F)) k (v m) =
      if k = m then 1 else 0)
    (hmix : ∀ l, E.P l (v 0) (v 2) = 0 ∧ E.P l (v 0) (v 3) = 0 ∧
      E.P l (v 1) (v 2) = 0 ∧ E.P l (v 1) (v 3) = 0)
    (t₀ t₁ : F) (ht : t₀ ≠ 0 ∨ t₁ ≠ 0)
    (hsq : ∀ l, E.IsSquare l → E.a l (t₀ • v 0 + t₁ • v 1) = 0) : False := by
  have hai (m : Fin 4) : E.a i (v m) = if 0 = m then 1 else 0 := by simpa using hv 0 m
  have hbi (m : Fin 4) : E.b i (v m) = if 1 = m then 1 else 0 := by simpa using hv 1 m
  have haj (m : Fin 4) : E.a j (v m) = if 2 = m then 1 else 0 := by simpa using hv 2 m
  have hxy : LinearIndependent F ![t₀ • v 0 + t₁ • v 1, v 2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (E.a j) hst
    have h2 := congrArg (E.a i) hst
    have h3 := congrArg (E.b i) hst
    simp only [map_add, map_smul, smul_eq_mul, haj, hai, hbi, map_zero] at h1 h2 h3
    norm_num at h1 h2 h3
    refine ⟨?_, h1⟩
    rcases ht with ht | ht
    · rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 ht
    · rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3 ht
  apply E.not_all_dyads_vanish hxy
  intro l
  by_cases hl : E.IsSquare l
  · rw [hsq l hl, zero_mul]
  have hind := (E.not_isSquare_iff hc l).mp hl
  obtain ⟨m02, m03, m12, m13⟩ := hmix l
  simp only [P] at m02 m03 m12 m13
  have hpl := productPolar_plucker (E.a l) (E.b l) (v 0) (v 1) (v 2) (v 3)
  rw [m02, m13, m03, m12] at hpl
  have hprod : productPolar (E.a l) (E.b l) (v 0) (v 1) *
      productPolar (E.a l) (E.b l) (v 2) (v 3) = 0 := by
    linear_combination hpl
  rcases mul_eq_zero.mp hprod with h01 | h23
  · have hrad := productPolar_radical hind (v := t₀ • v 0 + t₁ • v 1)
      (productPolar_eq_zero_of_dual _ v hv _ _ _ fun m => by
        rw [productPolar_pair_right]
        fin_cases m
        · simp [productPolar_self, h01]
        · simp only [Fin.mk_one]
          rw [productPolar_symm _ _ (v 1) (v 0), h01, productPolar_self]
          ring
        · simp only [Fin.reduceFinMk]
          rw [productPolar_symm _ _ (v 2) (v 0), productPolar_symm _ _ (v 2) (v 1), m02, m12]
          ring
        · simp only [Fin.reduceFinMk]
          rw [productPolar_symm _ _ (v 3) (v 0), productPolar_symm _ _ (v 3) (v 1), m03, m13]
          ring)
    rw [hrad.1, zero_mul]
  · have hrad := productPolar_radical hind (v := v 2)
      (productPolar_eq_zero_of_dual _ v hv _ _ _ fun m => by
        fin_cases m
        · exact m02
        · exact m12
        · exact productPolar_self _ _ _
        · simp only [Fin.reduceFinMk]
          rw [productPolar_symm]
          exact h23)
    rw [hrad.2, mul_zero]

/-- Complementary planes whose polar forms have mixed blocks proportional to a fixed nonzero
block are impossible when no summand is square. -/
theorem complementary_mixed_ne_zero [CharP F 2] (hc : Fintype.card ι = 9) (i j : ι)
    (v : Fin 4 → Vec 4 F)
    (hv : ∀ k m, (![E.a i, E.b i, E.a j, E.b j] : Fin 4 → Dual F (Vec 4 F)) k (v m) =
      if k = m then 1 else 0)
    (B13 B14 B23 B24 : F) (hB : B13 ≠ 0 ∨ B14 ≠ 0 ∨ B23 ≠ 0 ∨ B24 ≠ 0)
    (hmix : ∀ l, ∃ u : F, E.P l (v 0) (v 2) = u * B13 ∧ E.P l (v 0) (v 3) = u * B14 ∧
      E.P l (v 1) (v 2) = u * B23 ∧ E.P l (v 1) (v 3) = u * B24)
    (hns : ∀ l, ¬ E.IsSquare l) : False := by
  have hai (m : Fin 4) : E.a i (v m) = if 0 = m then 1 else 0 := by simpa using hv 0 m
  have hbi (m : Fin 4) : E.b i (v m) = if 1 = m then 1 else 0 := by simpa using hv 1 m
  have haj (m : Fin 4) : E.a j (v m) = if 2 = m then 1 else 0 := by simpa using hv 2 m
  have hbj (m : Fin 4) : E.b j (v m) = if 3 = m then 1 else 0 := by simpa using hv 3 m
  let Λ : LinearMap.BilinForm F (Vec 4 F) →ₗ[F] F :=
    B24 • bilinearEvaluation (v 0) (v 2) + B23 • bilinearEvaluation (v 0) (v 3) +
      B14 • bilinearEvaluation (v 2) (v 1) + B13 • bilinearEvaluation (v 3) (v 1)
  have hΛ (Q : LinearMap.BilinForm F (Vec 4 F)) : Λ Q = B24 * Q (v 0) (v 2) +
      B23 * Q (v 0) (v 3) + B14 * Q (v 2) (v 1) + B13 * Q (v 3) (v 1) := by
    simp [Λ]
  have hdy : ∀ l, Λ (bilinearProduct (E.a l) (E.b l)) = 0 := by
    intro l
    rw [hΛ]
    simp only [bilinearProduct_apply]
    obtain ⟨u, g1, g2, g3, g4⟩ := hmix l
    simp only [P, productPolar] at g1 g2 g3 g4
    have hm := exists_minor_ne_zero _ v hv ((E.not_isSquare_iff hc l).mp (hns l))
    have := mixed_certificate (E.a l (v 0)) (E.a l (v 1)) (E.a l (v 2)) (E.a l (v 3))
      (E.b l (v 0)) (E.b l (v 1)) (E.b l (v 2)) (E.b l (v 3)) u B13 B14 B23 B24 g1 g2 g3 g4 hm
    linear_combination this
  have hA (g h : Dual F (Vec 4 F)) :
      B24 * (g (v 0) * h (v 2) - h (v 0) * g (v 2)) + B23 * (g (v 0) * h (v 3) - h (v 0) * g (v 3)) +
        B14 * (g (v 2) * h (v 1) - h (v 2) * g (v 1)) +
        B13 * (g (v 3) * h (v 1) - h (v 3) * g (v 1)) = 0 := by
    have := E.functional_alternating_eq_zero Λ hdy (bilinearProduct g h - bilinearProduct h g)
      (fun x => by simp only [LinearMap.sub_apply, bilinearProduct_apply]; ring)
    rw [hΛ] at this
    simpa only [LinearMap.sub_apply, bilinearProduct_apply] using this
  have e1 := hA (E.a i) (E.a j)
  have e2 := hA (E.a i) (E.b j)
  have e3 := hA (E.b i) (E.a j)
  have e4 := hA (E.b i) (E.b j)
  simp only [hai, hbi, haj, hbj] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  rcases hB with h | h | h | h
  · exact h e4
  · exact h e3
  · exact h e2
  · exact h e1

end WedgeDecomposition

end OctonionRank
