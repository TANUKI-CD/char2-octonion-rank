import OctonionRank.LowerBound.RegularTenFlatCongruence

/-! Dependent dyads on one side cannot have two labels with complementary polar
planes. In coordinates where the two planes are the coordinate planes, the polar span
is spanned by their two volume bivectors and at most one mixed bivector. When the mixed
part is degenerate, all polar parts lie in two planes of bivectors, each holding at most
three labels. Otherwise every label has factors of the form `(λu, μNu)`, and the
functional comparing the two mixed blocks kills every dyad but not every alternating
matrix. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The Plücker relation for the polar part of a dyad in characteristic two. -/
theorem polarPart_plucker [CharP F 2] (u v : Vec 4 F) :
    let P := RegularSide.polarPart (dyadMatrix u v)
    P 0 1 * P 2 3 + P 0 2 * P 1 3 + P 0 3 * P 1 2 = 0 := by
  intro P
  simp only [P, polarPart_dyadMatrix]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination (u 0 * v 1 * u 2 * v 3 + u 0 * v 1 * u 3 * v 2 + u 1 * v 0 * u 2 * v 3 +
    u 1 * v 0 * u 3 * v 2 + u 0 * v 2 * u 1 * v 3 + u 2 * v 0 * u 3 * v 1) * h2

namespace RegularSide

variable (s : RegularSide F)

/-- Ten polar parts cannot lie in the union of two subspaces each missing some polar
part. -/
theorem polar_two_subspaces_false [CharP F 2] (V₁ V₂ : Submodule F (Matrix (Fin 4) (Fin 4) F))
    (h : ∀ t, polarPart (s.dyad t) ∈ V₁ ∨ polarPart (s.dyad t) ∈ V₂)
    (t₁ : Fin 10) (ht₁ : polarPart (s.dyad t₁) ∉ V₁)
    (t₂ : Fin 10) (ht₂ : polarPart (s.dyad t₂) ∉ V₂) : False := by
  classical
  have small (V : Submodule F (Matrix (Fin 4) (Fin 4) F)) (t₀ : Fin 10)
      (ht₀ : polarPart (s.dyad t₀) ∉ V) :
      (Finset.univ.filter fun t => polarPart (s.dyad t) ∈ V).card ≤ 3 := by
    by_contra hc
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (Finset.univ.filter
      fun t => polarPart (s.dyad t) ∈ V).card by omega)
    exact ht₀ (s.polar_mem_of_four V S hSc (fun t ht => (Finset.mem_filter.mp (hS ht)).2) t₀)
  have h1 := small V₁ t₁ ht₁
  have h2 := small V₂ t₂ ht₂
  have hcover : (Finset.univ : Finset (Fin 10)) ⊆
      (Finset.univ.filter fun t => polarPart (s.dyad t) ∈ V₁) ∪
        (Finset.univ.filter fun t => polarPart (s.dyad t) ∈ V₂) := by
    intro t _
    rcases h t with h' | h' <;> simp [h']
  have := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  simp at this
  omega

end RegularSide

/-- Alternating matrices agreeing on the six upper entries are equal. -/
theorem alt_ext {M N : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (hN : IsAltMatrix N)
    (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3) (h23 : M 2 3 = N 2 3) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hM.1, hN.1] <;>
    first
    | assumption
    | rfl
    | (rw [hM.2, hN.2]; assumption)

theorem isAlt_smul {M : Matrix (Fin 4) (Fin 4) F} (c : F) (hM : IsAltMatrix M) :
    IsAltMatrix (c • M) := (altSubmodule F).smul_mem c hM

theorem isAlt_add {M N : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (hN : IsAltMatrix N) :
    IsAltMatrix (M + N) := (altSubmodule F).add_mem hM hN

namespace RegularSide

variable (s : RegularSide F)

theorem dyad_eq (t : Fin 10) : s.dyad t = dyadMatrix (s.x t) (s.y t) := rfl

/-- Two labels whose factors are the four coordinate vectors, with polar span of dimension
at most three. The polar span is then three-dimensional and every nonsquare label has its
two factors in a plane `⟨(l,0,m r₁₂,m r₁₃),(0,l,m r₀₂,m r₀₃)⟩` for a nondegenerate mixed
block `r`. -/
theorem complementary_canonical_structure [CharP F 2] [IsAlgClosed F]
    (hle3 : finrank F s.polarSpan ≤ 3)
    (a b : Fin 10) (hxa : s.x a = Pi.single 0 1) (hya : s.y a = Pi.single 1 1)
    (hxb : s.x b = Pi.single 2 1) (hyb : s.y b = Pi.single 3 1) :
    finrank F s.polarSpan = 3 ∧ ∃ r02 r03 r12 r13 : F, r02 * r13 + r03 * r12 ≠ 0 ∧
      ∀ u, PairIndependent (s.x u) (s.y u) → ∃ l m : F, (l ≠ 0 ∨ m ≠ 0) ∧
        s.x u ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]} ∧
        s.y u ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]} := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let ω : Fin 10 → Matrix (Fin 4) (Fin 4) F := fun t => polarPart (s.dyad t)
  have hωalt (t : Fin 10) : IsAltMatrix (ω t) := polarPart_dyadMatrix_isAlt _ _
  have hpl (t : Fin 10) : ω t 0 1 * ω t 2 3 + ω t 0 2 * ω t 1 3 + ω t 0 3 * ω t 1 2 = 0 :=
    polarPart_plucker (s.x t) (s.y t)
  have hωe (t : Fin 10) (i j : Fin 4) : ω t i j = s.x t i * s.y t j + s.x t j * s.y t i := rfl
  have ea (i j : Fin 4) : ω a i j = (Pi.single 0 1 : Vec 4 F) i * (Pi.single 1 1 : Vec 4 F) j +
      (Pi.single 0 1 : Vec 4 F) j * (Pi.single 1 1 : Vec 4 F) i := by rw [hωe, hxa, hya]
  have eb (i j : Fin 4) : ω b i j = (Pi.single 2 1 : Vec 4 F) i * (Pi.single 3 1 : Vec 4 F) j +
      (Pi.single 2 1 : Vec 4 F) j * (Pi.single 3 1 : Vec 4 F) i := by rw [hωe, hxb, hyb]
  have a01 : ω a 0 1 = 1 := by rw [ea]; simp
  have a02 : ω a 0 2 = 0 := by rw [ea]; simp
  have a03 : ω a 0 3 = 0 := by rw [ea]; simp
  have a12 : ω a 1 2 = 0 := by rw [ea]; simp
  have a13 : ω a 1 3 = 0 := by rw [ea]; simp
  have a23 : ω a 2 3 = 0 := by rw [ea]; simp
  have b01 : ω b 0 1 = 0 := by rw [eb]; simp
  have b02 : ω b 0 2 = 0 := by rw [eb]; simp
  have b03 : ω b 0 3 = 0 := by rw [eb]; simp
  have b12 : ω b 1 2 = 0 := by rw [eb]; simp
  have b13 : ω b 1 3 = 0 := by rw [eb]; simp
  have b23 : ω b 2 3 = 1 := by rw [eb]; simp
  have hb_not_a : ω b ∉ Submodule.span F {ω a} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun (congrFun hc 2) 3
    simp only [Matrix.smul_apply, smul_eq_mul, a23, b23, mul_zero] at this
    exact zero_ne_one this
  have ha_not_b : ω a ∉ Submodule.span F {ω b} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun (congrFun hc 0) 1
    simp only [Matrix.smul_apply, smul_eq_mul, a01, b01, mul_zero] at this
    exact zero_ne_one this
  by_cases hall : ∀ u, ω u ∈ Submodule.span F {ω a, ω b}
  · exfalso
    apply s.polar_two_subspaces_false (Submodule.span F {ω a}) (Submodule.span F {ω b}) _
      b hb_not_a a ha_not_b
    intro u
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hall u)
    have e (i j : Fin 4) : ω u i j = α * ω a i j + β * ω b i j := by
      rw [← hαβ]; rfl
    have hp := hpl u
    rw [e 0 1, e 2 3, e 0 2, e 1 3, e 0 3, e 1 2, a01, a23, a02, a13, a03, a12, b01, b23, b02,
      b13, b03, b12] at hp
    have hαβ0 : α * β = 0 := by linear_combination hp
    rcases mul_eq_zero.mp hαβ0 with hα | hβ
    · right
      change ω u ∈ _
      rw [← hαβ, hα, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · left
      change ω u ∈ _
      rw [← hαβ, hβ, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  push_neg at hall
  obtain ⟨r, hr⟩ := hall
  -- the polar span is spanned by ω a, ω b, ω r
  have hpair : LinearIndependent F ![ω a, ω b] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have h1 := congrFun (congrFun hcd 0) 1
    have h3 := congrFun (congrFun hcd 2) 3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, a01, b01, a23, b23,
      Matrix.zero_apply] at h1 h3
    exact ⟨by linear_combination h1, by linear_combination h3⟩
  have hspan2 : finrank F (Submodule.span F {ω a, ω b}) = 2 := by
    rw [show ({ω a, ω b} : Set _) = Set.range ![ω a, ω b] from
      (Matrix.range_cons_cons_empty _ _ _).symm]
    rw [finrank_span_eq_card hpair, Fintype.card_fin]
  let V := Submodule.span F {ω a, ω b} ⊔ Submodule.span F {ω r}
  have hV3 : finrank F V = 3 := by
    rw [Submodule.finrank_sup_span_singleton hr, hspan2]
  have hVle : V ≤ s.polarSpan := by
    apply sup_le
    · rw [Submodule.span_le]
      intro M hM
      rcases hM with rfl | rfl
      · exact Submodule.subset_span ⟨a, rfl⟩
      · exact Submodule.subset_span ⟨b, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨r, rfl⟩
  have hU3 := hle3
  have hVeq : V = s.polarSpan := Submodule.eq_of_le_of_finrank_le hVle (by omega)
  have hU : finrank F s.polarSpan = 3 := by rw [← hVeq, hV3]
  have hmem (u : Fin 10) : ω u ∈ V := by
    rw [hVeq]; exact Submodule.subset_span ⟨u, rfl⟩
  -- coefficients of each polar part
  have hcoef (u : Fin 10) : ∃ c : F, ω u 0 2 = c * ω r 0 2 ∧ ω u 0 3 = c * ω r 0 3 ∧
      ω u 1 2 = c * ω r 1 2 ∧ ω u 1 3 = c * ω r 1 3 := by
    obtain ⟨M, hM, N, hN, hMN⟩ := Submodule.mem_sup.mp (hmem u)
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    refine ⟨c, ?_, ?_, ?_, ?_⟩ <;> rw [← hMN] <;>
      simp [Matrix.add_apply, Matrix.smul_apply, a02, a03, a12, a13, b02, b03, b12, b13]
  set r02 := ω r 0 2
  set r03 := ω r 0 3
  set r12 := ω r 1 2
  set r13 := ω r 1 3
  let δ := r02 * r13 + r03 * r12
  by_cases hδ : δ = 0
  · -- degenerate mixed part
    exfalso
    let B : Matrix (Fin 4) (Fin 4) F := ω r - ω r 0 1 • ω a - ω r 2 3 • ω b
    have hBalt : IsAltMatrix B := by
      have := isAlt_add (isAlt_add (hωalt r) (isAlt_smul (-ω r 0 1) (hωalt a)))
        (isAlt_smul (-ω r 2 3) (hωalt b))
      convert this using 1
      simp [B, sub_eq_add_neg, neg_smul]
    have hB01 : B 0 1 = 0 := by simp [B, a01, b01]
    have hB23 : B 2 3 = 0 := by simp [B, a23, b23]
    have hB02 : B 0 2 = r02 := by simp [B, a02, b02, r02]
    have hB03 : B 0 3 = r03 := by simp [B, a03, b03, r03]
    have hB12 : B 1 2 = r12 := by simp [B, a12, b12, r12]
    have hB13 : B 1 3 = r13 := by simp [B, a13, b13, r13]
    apply s.polar_two_subspaces_false (Submodule.span F {ω a, B}) (Submodule.span F {ω b, B}) _
      b ?_ a ?_
    · intro u
      obtain ⟨c, c02, c03, c12, c13⟩ := hcoef u
      have hp := hpl u
      rw [c02, c03, c12, c13] at hp
      have hz : ω u 0 1 * ω u 2 3 = 0 := by
        have : c ^ 2 * δ = 0 := by rw [hδ, mul_zero]
        linear_combination hp - this
      rcases mul_eq_zero.mp hz with h0 | h0
      · right
        refine Submodule.mem_span_pair.mpr ⟨ω u 2 3, c, ?_⟩
        apply alt_ext (isAlt_add (isAlt_smul _ (hωalt b)) (isAlt_smul _ hBalt)) (hωalt u) <;>
          simp [hB01, hB23, hB02, hB03, hB12, hB13, b01, b02, b03, b12, b13, b23, h0, c02, c03,
            c12, c13]
      · left
        refine Submodule.mem_span_pair.mpr ⟨ω u 0 1, c, ?_⟩
        apply alt_ext (isAlt_add (isAlt_smul _ (hωalt a)) (isAlt_smul _ hBalt)) (hωalt u) <;>
          simp [hB01, hB23, hB02, hB03, hB12, hB13, a01, a02, a03, a12, a13, a23, h0, c02, c03,
            c12, c13]
    · intro h
      obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp h
      have := congrFun (congrFun hpq 2) 3
      change p * ω a 2 3 + q * B 2 3 = ω b 2 3 at this
      rw [a23, hB23, b23] at this
      simp at this
    · intro h
      obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp h
      have := congrFun (congrFun hpq 0) 1
      change p * ω b 0 1 + q * B 0 1 = ω a 0 1 at this
      rw [b01, hB01, a01] at this
      simp at this
  · -- nondegenerate mixed part
    refine ⟨hU, r02, r03, r12, r13, hδ, fun u hnu => ?_⟩
    obtain ⟨c, c02, c03, c12, c13⟩ := hcoef u
    have hp := hpl u
    rw [c02, c03, c12, c13] at hp
    by_cases hα : ω u 0 1 = 0
    · have hc : c = 0 := by
        have : c ^ 2 * δ = 0 := by
          rw [hα, zero_mul, zero_add] at hp; linear_combination hp
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_right hδ)
      have hEq : polarPart (dyadMatrix (s.x u) (s.y u)) =
          ω u 2 3 • polarPart (dyadMatrix (Pi.single 2 1) (Pi.single 3 1)) := by
        apply alt_ext (hωalt u) (isAlt_smul _ (polarPart_dyadMatrix_isAlt _ _)) <;>
          simp [polarPart_dyadMatrix, Matrix.smul_apply] <;>
          first
          | exact hα
          | (rw [show ω u 0 2 = _ from c02, hc]; ring)
          | (rw [show ω u 0 3 = _ from c03, hc]; ring)
          | (rw [show ω u 1 2 = _ from c12, hc]; ring)
          | (rw [show ω u 1 3 = _ from c13, hc]; ring)
          | rfl
      obtain ⟨hxu, hyu⟩ := mem_span_of_polarPart_eq _ hnu hEq
      have hsub : Submodule.span F {(Pi.single 2 1 : Vec 4 F), Pi.single 3 1} ≤
          Submodule.span F {![0, 0, 1 * r12, 1 * r13], ![0, 0, 1 * r02, 1 * r03]} := by
        have hD : r12 * r03 - r02 * r13 ≠ 0 := by
          intro h; apply hδ; linear_combination h + (r02 * r13) * h2
        obtain ⟨Di, hDi⟩ : ∃ Di : F, (r12 * r03 - r02 * r13) * Di = 1 :=
          ⟨(r12 * r03 - r02 * r13)⁻¹, mul_inv_cancel₀ hD⟩
        rw [Submodule.span_le]
        intro w hw
        rcases hw with rfl | rfl
        · refine Submodule.mem_span_pair.mpr ⟨r03 * Di, -(r13 * Di), ?_⟩
          funext i
          fin_cases i
          · simp
          · simp
          · simp; linear_combination hDi
          · simp; ring
        · refine Submodule.mem_span_pair.mpr ⟨-(r02 * Di), r12 * Di, ?_⟩
          funext i
          fin_cases i
          · simp
          · simp
          · simp; ring
          · simp; linear_combination hDi
      exact ⟨0, 1, Or.inr one_ne_zero, by simpa using hsub hxu, by simpa using hsub hyu⟩
    · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (ω u 0 1) (by norm_num : 0 < 2)
      have hl0 : l ≠ 0 := by rintro rfl; exact hα (by rw [← hl]; ring)
      let μ := c / l
      let P₁ : Vec 4 F := ![l, 0, μ * r12, μ * r13]
      let P₂ : Vec 4 F := ![0, l, μ * r02, μ * r03]
      have hβ : ω u 2 3 = μ ^ 2 * δ := by
        have hlα : l ^ 2 ≠ 0 := pow_ne_zero 2 hl0
        have : ω u 0 1 * ω u 2 3 = c ^ 2 * δ := by linear_combination hp - (c ^ 2 * δ) * h2
        rw [← hl] at this
        simp only [μ, div_pow]
        rw [div_mul_eq_mul_div, eq_div_iff hlα]
        linear_combination this
      have hEq : polarPart (dyadMatrix (s.x u) (s.y u)) = (1 : F) • polarPart (dyadMatrix P₁ P₂) := by
        rw [one_smul]
        apply alt_ext (hωalt u) (polarPart_dyadMatrix_isAlt _ _)
        · change ω u 0 1 = _; rw [← hl]; simp [polarPart_dyadMatrix, P₁, P₂]; ring
        · change ω u 0 2 = _; rw [c02]; simp [polarPart_dyadMatrix, P₁, P₂, μ]; field_simp
        · change ω u 0 3 = _; rw [c03]; simp [polarPart_dyadMatrix, P₁, P₂, μ]; field_simp
        · change ω u 1 2 = _; rw [c12]; simp [polarPart_dyadMatrix, P₁, P₂, μ]; field_simp
        · change ω u 1 3 = _; rw [c13]; simp [polarPart_dyadMatrix, P₁, P₂, μ]; field_simp
        · change ω u 2 3 = _; rw [hβ]; simp [polarPart_dyadMatrix, P₁, P₂, δ]; ring
      obtain ⟨hxu, hyu⟩ := mem_span_of_polarPart_eq _ hnu hEq
      exact ⟨l, μ, Or.inl hl0, hxu, hyu⟩

/-- The mixed-block functional vanishes on dyads with factors in a plane of the
nondegenerate family. -/
theorem equal_blocks_dyad_zero (r02 r03 r12 r13 l m : F) {x y : Vec 4 F}
    (hx : x ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]})
    (hy : y ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]}) :
    r13 * (x 2 * y 0) + r03 * (x 2 * y 1) - r12 * (x 0 * y 3) - r02 * (x 1 * y 3) = 0 := by
  obtain ⟨p1, p2, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨q1, q2, rfl⟩ := Submodule.mem_span_pair.mp hy
  simp
  ring

/-- Dependent dyads exclude two labels whose factors are the four coordinate vectors. -/
theorem complementary_canonical_false [CharP F 2] [IsAlgClosed F]
    (hrel : ¬ LinearIndependent F s.dyad) (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (a b : Fin 10) (hxa : s.x a = Pi.single 0 1) (hya : s.y a = Pi.single 1 1)
    (hxb : s.x b = Pi.single 2 1) (hyb : s.y b = Pi.single 3 1) : False := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨hU, r02, r03, r12, r13, hδ, hfac⟩ := s.complementary_canonical_structure
    (s.finrank_polarSpan_le_three hrel) a b hxa hya hxb hyb
  have hnsq (t : Fin 10) : PairIndependent (s.x t) (s.y t) := by
    apply pairIndependent_of_not_proportional (hx t)
    intro c hc
    exact s.polarPart_ne_zero_of_three hrel hx hy hU t (by
      rw [dyad_eq, hc]; ext i j; rw [polarPart_dyadMatrix]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
      linear_combination (c * s.x t i * s.x t j) * h2)
  let f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F :=
    { toFun := fun M => r13 * M 2 0 + r03 * M 2 1 - r12 * M 0 3 - r02 * M 1 3
      map_add' := fun M N => by simp only [Matrix.add_apply]; ring
      map_smul' := fun c M => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Am : Matrix (Fin 4) (Fin 4) F := !![0, 0, 0, r03; 0, 0, 0, r13; 0, 0, 0, 0; r03, r13, 0, 0]
  have hAm : IsAltMatrix Am := ⟨fun i => by fin_cases i <;> rfl,
    fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩
  have hfA : f Am ≠ 0 := by
    change r13 * Am 2 0 + r03 * Am 2 1 - r12 * Am 0 3 - r02 * Am 1 3 ≠ 0
    simp [Am, Matrix.vecHead, Matrix.vecTail]
    intro h
    apply hδ
    linear_combination -h - (r12 * r03 + r02 * r13) * h2 + (r02 * r13 + r03 * r12) * h2
  obtain ⟨u, hu⟩ := s.exists_functional_dyad_ne_zero f hAm hfA
  apply hu
  obtain ⟨l, m, -, hxu, hyu⟩ := hfac u (hnsq u)
  exact equal_blocks_dyad_zero r02 r03 r12 r13 l m hxu hyu

end RegularSide

end OctonionRank
