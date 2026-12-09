import OctonionRank.LowerBound.SingularSixCircuitJets

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]

theorem chartAt_linForm_of_frame {x : Fin 3 → F} (P : PointFrame x) :
    chartAt x P.a P.b (linForm P.m) = 1 ∧ chartAt x P.a P.b (linForm P.u) = X 0 ∧
      chartAt x P.a P.b (linForm P.v) = X 1 := by
  refine ⟨?_,?_,?_⟩ <;> rw [chartAt_linForm]
  · rw [P.mx,P.ma,P.mb]; simp
  · rw [P.ux,P.ua,P.ub]; simp
  · rw [P.vx,P.va,P.vb]; simp

theorem highOrder_chart_linForm_of_vanish {x a b c : Fin 3 → F} (h : dot c x = 0) :
    HighOrder (chartAt x a b (linForm c)) 1 := by
  intro m hm
  have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (by omega)
  subst hm0
  rw [chartAt_linForm,h]
  simp [MvPolynomial.coeff_X_mul']

theorem constantCoeff_chart_linForm (x a b c : Fin 3 → F) :
    constantCoeff (chartAt x a b (linForm c)) = dot c x := by
  rw [chartAt_linForm]; simp

/-- A form vanishing at `y` and equal to one at `x`, for non-proportional points. -/
noncomputable def separatingForm {y : Fin 3 → F} (P : PointFrame y) (x : Fin 3 → F) : Fin 3 → F :=
  if dot P.u x ≠ 0 then (dot P.u x)⁻¹ • P.u else (dot P.v x)⁻¹ • P.v

theorem separatingForm_spec {y : Fin 3 → F} (P : PointFrame y) (x : Fin 3 → F)
    (hxy : ∀ c : F, x ≠ c • y) :
    dot (separatingForm P x) y = 0 ∧ dot (separatingForm P x) x = 1 := by
  have hdot (c : F) (w z : Fin 3 → F) : dot (c • w) z = c * dot w z := by
    simp [dot,Finset.mul_sum,mul_assoc]
  unfold separatingForm
  by_cases hu : dot P.u x ≠ 0
  · rw [if_pos hu,hdot,hdot,P.ux]
    exact ⟨mul_zero _,inv_mul_cancel₀ hu⟩
  · rw [if_neg hu,hdot,hdot,P.vx]
    push_neg at hu
    have hv : dot P.v x ≠ 0 := by
      intro hv
      apply hxy (dot P.m x)
      have := P.decompose x
      rw [hu,hv,zero_smul,zero_smul,add_zero,add_zero] at this
      exact this
    exact ⟨mul_zero _,inv_mul_cancel₀ hv⟩

/-- Forms of degree `D` vanishing to the prescribed orders at the prescribed points. -/
noncomputable def jetVanishingSubspace (D : ℕ) (X : Finset (Fin 3 → F))
    (P : ∀ x : X, PointFrame x.1) (s : X → ℕ) :
    Submodule F (homogeneousSubmodule (Fin 3) F D) where
  carrier := {p | ∀ x : X, VanishesToOrder x.1 (P x).a (P x).b p.1 (s x)}
  add_mem' {p q} hp hq x := by
    have := highOrder_add (hp x) (hq x)
    simpa [VanishesToOrder,HighOrder,map_add] using this
  zero_mem' x := by
    intro m _
    simp
  smul_mem' c p hp x := by
    have := highOrder_smul c (hp x)
    simpa [VanishesToOrder,HighOrder,map_smul] using this

/-- Exponent pairs `(i,j)` with `i + j < s`. -/
def lowPairs (s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range s ×ˢ Finset.range s).filter (fun p => p.1 + p.2 < s)

theorem lowPairs_card (s : ℕ) : (lowPairs s).card = (s+1).choose 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hSplit : lowPairs (s+1) = lowPairs s ∪ (Finset.range (s+1)).image (fun i => (i,s-i)) := by
      ext ⟨i,j⟩
      simp only [lowPairs,Finset.mem_union,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij⟩
        by_cases h : i + j < s
        · left; exact ⟨⟨by omega,by omega⟩,h⟩
        · right; exact ⟨i,by omega,by ext <;> simp <;> omega⟩
      · rintro (⟨⟨hi,hj⟩,hij⟩ | ⟨k,hk,he⟩)
        · exact ⟨⟨by omega,by omega⟩,by omega⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          exact ⟨⟨by omega,by omega⟩,by omega⟩
    have hDis : Disjoint (lowPairs s) ((Finset.range (s+1)).image (fun i => (i,s-i))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i,j⟩ h1 h2
      simp only [lowPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_image,
        Prod.mk.injEq] at h1 h2
      obtain ⟨k,hk,rfl,rfl⟩ := h2
      omega
    rw [hSplit,Finset.card_union_of_disjoint hDis,ih,Finset.card_image_of_injective _
      (fun a b h => by simpa using congrArg Prod.fst h),Finset.card_range]
    rw [show s + 1 + 1 = (s+1) + 1 from rfl,Nat.choose_succ_succ' (s+1) 1,Nat.choose_one_right]
    simp only [Nat.reduceAdd]
    omega

theorem X0_pow_mul_X1_pow (a b : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) F) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,one_mul]

theorem single01_degree (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).degree = a + b := by
  rw [map_add,Finsupp.degree_single,Finsupp.degree_single]

theorem single01_inj {a b a' b' : ℕ}
    (h : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = Finsupp.single 0 a' + Finsupp.single 1 b') :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp at h0 h1
  exact ⟨h0,h1⟩

section Construction

variable (D : ℕ) (Xs : Finset (Fin 3 → F)) (P : ∀ x : Xs, PointFrame x.1) (s : Xs → ℕ)

/-- The interpolating form attached to a point and an exponent pair. -/
noncomputable def jetForm (x : Xs) (p : ℕ × ℕ) : MvPolynomial (Fin 3) F :=
  (∏ y ∈ Finset.univ.erase x, linForm (separatingForm (P y) x.1) ^ s y) *
    linForm (P x).u ^ p.1 * linForm (P x).v ^ p.2 *
    linForm (P x).m ^ (D - (∑ y ∈ Finset.univ.erase x, s y) - p.1 - p.2)

theorem jetForm_isHomogeneous (hD : ∑ x, s x ≤ D) (x : Xs) (p : ℕ × ℕ) (hp : p ∈ lowPairs (s x)) :
    (jetForm D Xs P s x p).IsHomogeneous D := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hRest : (∑ y ∈ Finset.univ.erase x, s y) + s x ≤ D := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ x)]; exact hD
  have hProd : (∏ y ∈ Finset.univ.erase x, linForm (separatingForm (P y) x.1) ^ s y).IsHomogeneous
      (∑ y ∈ Finset.univ.erase x, s y) := by
    have := IsHomogeneous.prod (Finset.univ.erase x)
      (fun y => linForm (separatingForm (P y) x.1) ^ s y) (fun y => 1 * s y)
      (fun y _ => (linForm_isHomogeneous _).pow (s y))
    simpa using this
  have h := ((hProd.mul ((linForm_isHomogeneous (P x).u).pow p.1)).mul
    ((linForm_isHomogeneous (P x).v).pow p.2)).mul
    ((linForm_isHomogeneous (P x).m).pow (D - (∑ y ∈ Finset.univ.erase x, s y) - p.1 - p.2))
  have hdeg : (∑ y ∈ Finset.univ.erase x, s y) + 1 * p.1 + 1 * p.2 +
      1 * (D - (∑ y ∈ Finset.univ.erase x, s y) - p.1 - p.2) = D := by omega
  rw [hdeg] at h
  exact h

theorem jetForm_high_at_other (hNP : ∀ x y : Xs, x ≠ y → ∀ c : F, x.1 ≠ c • y.1)
    (x y : Xs) (hxy : x ≠ y) (p : ℕ × ℕ) :
    HighOrder (chartAt y.1 (P y).a (P y).b (jetForm D Xs P s x p)) (s y) := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ y⟩
  have hSplit : jetForm D Xs P s x p = linForm (separatingForm (P y) x.1) ^ s y *
      ((∏ z ∈ (Finset.univ.erase x).erase y, linForm (separatingForm (P z) x.1) ^ s z) *
        linForm (P x).u ^ p.1 * linForm (P x).v ^ p.2 *
        linForm (P x).m ^ (D - (∑ y ∈ Finset.univ.erase x, s y) - p.1 - p.2)) := by
    rw [jetForm,← Finset.mul_prod_erase _ _ hy]
    ring
  rw [hSplit,map_mul,map_pow]
  apply highOrder_mul_left
  apply highOrder_pow
  exact highOrder_chart_linForm_of_vanish (separatingForm_spec (P y) x.1 (hNP x y hxy)).1

/-- The unit factor of the interpolating forms at their own point. -/
noncomputable def jetUnit (x : Xs) : MvPolynomial (Fin 2) F :=
  chartAt x.1 (P x).a (P x).b (∏ y ∈ Finset.univ.erase x, linForm (separatingForm (P y) x.1) ^ s y)

theorem jetUnit_constantCoeff (hNP : ∀ x y : Xs, x ≠ y → ∀ c : F, x.1 ≠ c • y.1) (x : Xs) :
    constantCoeff (jetUnit Xs P s x) = 1 := by
  rw [jetUnit,map_prod,map_prod]
  apply Finset.prod_eq_one
  intro y hy
  rw [map_pow,map_pow,constantCoeff_chart_linForm,
    (separatingForm_spec (P y) x.1 (hNP x y (Finset.mem_erase.mp hy).1.symm)).2,one_pow]

theorem jetForm_chart_self (x : Xs) (p : ℕ × ℕ) :
    chartAt x.1 (P x).a (P x).b (jetForm D Xs P s x p) =
      jetUnit Xs P s x * (MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2) := by
  obtain ⟨hm,hu,hv⟩ := chartAt_linForm_of_frame (P x)
  rw [jetForm,jetUnit,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,hm,hu,hv,one_pow,mul_one]
  ring

end Construction

/-- Distinct points with prescribed orders impose independent jet conditions on forms of large
degree: the codimension of the forms vanishing to these orders is at least the jet count. -/
theorem jet_codim_lower (D : ℕ) (Xs : Finset (Fin 3 → F)) (P : ∀ x : Xs, PointFrame x.1) (s : Xs → ℕ)
    (hNP : ∀ x y : Xs, x ≠ y → ∀ c : F, x.1 ≠ c • y.1) (hD : ∑ x, s x ≤ D) :
    ∑ x, (s x + 1).choose 2 ≤
      finrank F (homogeneousSubmodule (Fin 3) F D ⧸ jetVanishingSubspace D Xs P s) := by
  have hFin : Module.Finite F (homogeneousSubmodule (Fin 3) F D) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F D)
  let ι := Σ x : Xs, ↥(lowPairs (s x))
  let e (i : ι) : homogeneousSubmodule (Fin 3) F D :=
    ⟨jetForm D Xs P s i.1 i.2.1,jetForm_isHomogeneous D Xs P s hD i.1 i.2.1 i.2.2⟩
  let v (i : ι) := (jetVanishingSubspace D Xs P s).mkQ (e i)
  have hLI : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ i, c i • e i) ∈ jetVanishingSubspace D Xs P s := by
      have h0 : (jetVanishingSubspace D Xs P s).mkQ (∑ i, c i • e i) = 0 := by
        rw [map_sum]; simpa [v,map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    rintro ⟨x0,p0,hp0⟩
    have hTot := hmem x0
    -- total chart at x0
    have hTot' : HighOrder (chartAt x0.1 (P x0).a (P x0).b (∑ i, c i • jetForm D Xs P s i.1 i.2.1))
        (s x0) := by
      have : (∑ i, c i • e i).1 = ∑ i, c i • jetForm D Xs P s i.1 i.2.1 := by
        simp [e,Submodule.coe_sum]
      rw [← this]; exact hTot
    rw [Fintype.sum_sigma] at hTot'
    rw [map_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ x0),map_sum] at hTot'
    have hOthers : HighOrder (∑ x ∈ Finset.univ.erase x0, chartAt x0.1 (P x0).a (P x0).b
        (∑ p : ↥(lowPairs (s x)), c ⟨x,p⟩ • jetForm D Xs P s x p.1)) (s x0) := by
      apply highOrder_sum
      intro x hx
      rw [map_sum]
      apply highOrder_sum
      intro p _
      rw [map_smul]
      exact highOrder_smul _ (jetForm_high_at_other D Xs P s hNP x x0 (Finset.mem_erase.mp hx).1 p.1)
    have hSelf : HighOrder (chartAt x0.1 (P x0).a (P x0).b
        (∑ p : ↥(lowPairs (s x0)), c ⟨x0,p⟩ • jetForm D Xs P s x0 p.1)) (s x0) := by
      have h := highOrder_add hTot' (highOrder_smul (-1) hOthers)
      simpa [neg_one_smul,add_neg_cancel_right] using h
    have hQ : (∑ p : ↥(lowPairs (s x0)), c ⟨x0,p⟩ • (MvPolynomial.X 0 ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2 :
        MvPolynomial (Fin 2) F)) = 0 := by
      apply eq_zero_of_unit_mul_highOrder (W := jetUnit Xs P s x0) (s := s x0)
      · rw [← MvPolynomial.constantCoeff_eq,jetUnit_constantCoeff Xs P s hNP x0]; exact one_ne_zero
      · intro m hm
        have hsub := MvPolynomial.support_sum (s := Finset.univ) (f := fun p : ↥(lowPairs (s x0)) =>
          c ⟨x0,p⟩ • (MvPolynomial.X 0 ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2 : MvPolynomial (Fin 2) F)) hm
        obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hsub
        have hp' := MvPolynomial.support_smul hp
        rw [X0_pow_mul_X1_pow] at hp'
        have hm' := Finset.mem_of_subset (MvPolynomial.support_monomial_subset) hp'
        rw [Finset.mem_singleton] at hm'
        rw [hm',single01_degree]
        exact (Finset.mem_filter.mp p.2).2
      · rw [Finset.mul_sum]
        have : (∑ p : ↥(lowPairs (s x0)), jetUnit Xs P s x0 * (c ⟨x0,p⟩ • (MvPolynomial.X 0 ^ p.1.1 *
            MvPolynomial.X 1 ^ p.1.2))) = chartAt x0.1 (P x0).a (P x0).b
            (∑ p : ↥(lowPairs (s x0)), c ⟨x0,p⟩ • jetForm D Xs P s x0 p.1) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [map_smul,jetForm_chart_self,mul_smul_comm]
        rw [this]; exact hSelf
    have hc0 := congrArg (fun Q : MvPolynomial (Fin 2) F =>
      Q.coeff (Finsupp.single 0 p0.1 + Finsupp.single 1 p0.2)) hQ
    simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply,X0_pow_mul_X1_pow,
      AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul] at hc0
    rw [Finset.sum_eq_single ⟨p0,hp0⟩] at hc0
    · simpa [MvPolynomial.coeff_monomial] using hc0
    · intro p _ hne
      rw [MvPolynomial.coeff_monomial,if_neg,mul_zero]
      intro he
      obtain ⟨h1,h2⟩ := single01_inj he
      exact hne (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCard := hLI.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hCard
  simpa [lowPairs_card] using hCard

end OctonionRank
