import OctonionRank.LowerBound.SingularSixCircuitLineOrder

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]

theorem highOrder_prod_count {ι : Type*} (T : Finset ι) (P : ι → MvPolynomial (Fin 2) F) :
    HighOrder (∏ j ∈ T, P j) (T.filter (fun j => HighOrder (P j) 1)).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.filter_empty,Finset.card_empty]
    exact fun m hm => absurd hm (Nat.not_lt_zero _)
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha,Finset.filter_insert]
    by_cases h : HighOrder (P a) 1
    · rw [if_pos h,Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1),
        add_comm]
      exact highOrder_mul h ih
    · rw [if_neg h,mul_comm]
      exact highOrder_mul_left ih

/-- A homogeneous linear polynomial is the linear form of its coefficients. -/
theorem eq_linForm_of_isHomogeneous_one {p : MvPolynomial (Fin 3) F} (hp : p.IsHomogeneous 1) :
    ∃ c : Fin 3 → F, p = linForm c := by
  have hmem : p ∈ homogeneousSubmodule (Fin 3) F 1 := hp
  rw [homogeneousSubmodule_one_eq_span_X,Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c,hc⟩ := hmem
  refine ⟨c,?_⟩
  rw [← hc,linForm]
  simp only [smul_eq_C_mul]

theorem natTrailingDegree_prod_of_ne_zero {ι : Type*} (T : Finset ι) (P : ι → Polynomial F)
    (h : ∀ j ∈ T, P j ≠ 0) :
    (∏ j ∈ T, P j) ≠ 0 ∧ (∏ j ∈ T, P j).natTrailingDegree = ∑ j ∈ T, (P j).natTrailingDegree := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨h1,h2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ha0 := h a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact ⟨mul_ne_zero ha0 h1,by rw [Polynomial.natTrailingDegree_mul ha0 h1,h2]⟩

/-- Every nonzero polynomial has an initial homogeneous component. -/
theorem exists_initial_component {P : MvPolynomial (Fin 2) F} (hP : P ≠ 0) :
    ∃ s, HighOrder P s ∧ homogeneousComponent s P ≠ 0 := by
  have hex : ∃ n, homogeneousComponent n P ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    rw [← sum_homogeneousComponent P]
    exact Finset.sum_eq_zero (fun n _ => h n)
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  intro m hm
  have h0 : homogeneousComponent m.degree P = 0 := by
    by_contra hne; exact absurd (Nat.find_min' hex hne) (by omega)
  have := congrArg (fun Q : MvPolynomial (Fin 2) F => Q.coeff m) h0
  simpa [coeff_homogeneousComponent] using this

theorem linForm_eq_zero_of_frame {x : Fin 3 → F} (P : PointFrame x) (c : Fin 3 → F)
    (hx : dot c x = 0) (ha : dot c P.a = 0) (hb : dot c P.b = 0) : linForm c = 0 := by
  have hc : c = 0 := by
    funext i
    show c i = 0
    have he := P.decompose (Pi.single i 1)
    have hdot : dot c (Pi.single i 1) = c i := by simp [dot,Pi.single_apply]
    have hlin (r1 r2 r3 : F) (w1 w2 w3 : Fin 3 → F) :
        dot c (r1 • w1 + r2 • w2 + r3 • w3) = r1 * dot c w1 + r2 * dot c w2 + r3 * dot c w3 := by
      simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring
    rw [← hdot,he,hlin,hx,ha,hb]; ring
  rw [hc]; simp [linForm]

/-- The polynomial in the line directions that must not vanish for a group form at `x`. -/
noncomputable def lineAvoid (x a b : Fin 3 → F) (l : MvPolynomial (Fin 3) F) : MvPolynomial (Fin 2) F :=
  if MvPolynomial.eval x l = 0 then chartAt x a b l else 1

theorem lineAvoid_ne_zero {x : Fin 3 → F} (P : PointFrame x) {l : MvPolynomial (Fin 3) F}
    (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) : lineAvoid x P.a P.b l ≠ 0 := by
  unfold lineAvoid
  split_ifs with h
  · obtain ⟨c,rfl⟩ := eq_linForm_of_isHomogeneous_one hl
    rw [eval_linForm] at h
    intro hz
    rw [chartAt_linForm,h] at hz
    have h1 := congrArg (fun Q : MvPolynomial (Fin 2) F => Q.coeff (Finsupp.single 0 1)) hz
    have h2 := congrArg (fun Q : MvPolynomial (Fin 2) F => Q.coeff (Finsupp.single 1 1)) hz
    simp [MvPolynomial.coeff_X_mul',MvPolynomial.coeff_C,Finsupp.single_apply] at h1 h2
    exact hl0 (linForm_eq_zero_of_frame P c h h1 h2)
  · exact one_ne_zero

/-- Along a good direction, a group form restricts with order one when it vanishes at `x` and
order zero otherwise. -/
theorem lineRestrict_groupForm {x : Fin 3 → F} (P : PointFrame x) {l : MvPolynomial (Fin 3) F}
    (hl : l.IsHomogeneous 1) (c : Fin 2 → F)
    (hc : MvPolynomial.eval c (lineAvoid x P.a P.b l) ≠ 0) :
    lineRestrict c (chartAt x P.a P.b l) ≠ 0 ∧
      (lineRestrict c (chartAt x P.a P.b l)).natTrailingDegree =
        if MvPolynomial.eval x l = 0 then 1 else 0 := by
  obtain ⟨d,rfl⟩ := eq_linForm_of_isHomogeneous_one hl
  unfold lineAvoid at hc
  rw [eval_linForm] at hc ⊢
  split_ifs with h
  · rw [if_pos h] at hc
    have hHigh : HighOrder (chartAt x P.a P.b (linForm d)) 1 := highOrder_chart_linForm_of_vanish h
    apply lineRestrict_trailing_eq c hHigh
    have hcomp : homogeneousComponent 1 (chartAt x P.a P.b (linForm d)) =
        chartAt x P.a P.b (linForm d) := by
      apply homogeneousComponent_eq_self
      rw [chartAt_linForm,h,map_zero,zero_add]
      exact ((isHomogeneous_X F 0).mul (isHomogeneous_C _ _)).add ((isHomogeneous_X F 1).mul
        (isHomogeneous_C _ _))
    rw [hcomp]; exact hc
  · apply lineRestrict_trailing_eq c (fun m hm => absurd hm (Nat.not_lt_zero _))
    rw [homogeneousComponent_zero,eval_C,← constantCoeff_eq,constantCoeff_chart_linForm]
    exact h

/-- The vector-valued base order: some order valid for all coordinates, attained at one
coordinate along any direction where its initial form does not vanish. -/
theorem exists_vector_order {τ : Type*} [Fintype τ] (Q : τ → MvPolynomial (Fin 2) F)
    (hQ : ∃ t, Q t ≠ 0) :
    ∃ s t0, (∀ t, HighOrder (Q t) s) ∧ homogeneousComponent s (Q t0) ≠ 0 := by
  let T := Finset.univ.filter (fun t => Q t ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨t,ht⟩ := hQ; exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  have hord (t : τ) (ht : t ∈ T) := exists_initial_component (Finset.mem_filter.mp ht).2
  let ord (t : τ) : ℕ := if ht : t ∈ T then Classical.choose (hord t ht) else 0
  obtain ⟨t0,ht0,hmin⟩ := T.exists_min_image ord hT
  have hspec (t : τ) (ht : t ∈ T) : HighOrder (Q t) (ord t) ∧ homogeneousComponent (ord t) (Q t) ≠ 0 := by
    simp only [ord,dif_pos ht]; exact Classical.choose_spec (hord t ht)
  refine ⟨ord t0,t0,fun t => ?_,(hspec t0 ht0).2⟩
  by_cases ht : t ∈ T
  · exact highOrder_mono (hspec t ht).1 (hmin t ht)
  · have : Q t = 0 := by simpa [T] using ht
    rw [this]; exact highOrder_zero _

variable {ι κ τ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [Fintype η]

/-- Pointwise base orders of the two primitive Gale vectors: at every point, their orders sum to at
least the number of pole lines through it minus one, where the nonpole lines are those of the
common factor `h`. -/
theorem gale_pointwise_orders [Infinite F] (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (hLin : ∀ j, (ell j).IsHomogeneous 1) (hEll : ∀ j, ell j ≠ 0)
    (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (h : MvPolynomial (Fin 3) F) (f : τ → MvPolynomial (Fin 3) F) (q : η → MvPolynomial (Fin 3) F)
    (hEq : ∀ t k, galeClearedMatrix g ell G Fm t k = h * f t * q k)
    (N : Finset κ) (c0 : F) (hc0 : c0 ≠ 0) (hh : h = MvPolynomial.C c0 * ∏ j ∈ N, ell j)
    (x : Fin 3 → F) (P : PointFrame x) :
    ∃ sf sq : ℕ, (∀ t, VanishesToOrder x P.a P.b (f t) sf) ∧
      (∀ k, VanishesToOrder x P.a P.b (q k) sq) ∧
      (Finset.univ.filter (fun j => j ∉ N ∧ MvPolynomial.eval x (ell j) = 0)).card ≤ sf + sq + 1 := by
  let ch := chartAt x P.a P.b
  let pX := (Finset.univ.filter (fun j => j ∉ N ∧ MvPolynomial.eval x (ell j) = 0)).card
  by_cases hf : ∀ t, ch (f t) = 0
  · refine ⟨pX,0,fun t m _ => by rw [show (chartAt x P.a P.b) (f t) = 0 from hf t]; simp,
      fun k m hm => absurd hm (Nat.not_lt_zero _),by omega⟩
  by_cases hq : ∀ k, ch (q k) = 0
  · refine ⟨0,pX,fun t m hm => absurd hm (Nat.not_lt_zero _),
      fun k m _ => by rw [show (chartAt x P.a P.b) (q k) = 0 from hq k]; simp,by omega⟩
  push Not at hf hq
  obtain ⟨sf,tf,hsf,htf⟩ := exists_vector_order (fun t => ch (f t)) hf
  obtain ⟨sq,kq,hsq,hkq⟩ := exists_vector_order (fun k => ch (q k)) hq
  refine ⟨sf,sq,hsf,hsq,?_⟩
  -- a good direction
  let avoid : Option (Option κ) → MvPolynomial (Fin 2) F := fun o => match o with
    | none => homogeneousComponent sf (ch (f tf))
    | some none => homogeneousComponent sq (ch (q kq))
    | some (some j) => lineAvoid x P.a P.b (ell j)
  obtain ⟨c,hc⟩ := exists_common_nonroot (Finset.univ : Finset (Option (Option κ))) avoid
    (fun o _ => match o with
      | none => htf
      | some none => hkq
      | some (some j) => lineAvoid_ne_zero P (hLin j) (hEll j))
  have hcf := hc none (Finset.mem_univ _)
  have hcq := hc (some none) (Finset.mem_univ _)
  have hcl (j : κ) := hc (some (some j)) (Finset.mem_univ _)
  obtain ⟨hFne,hFt⟩ := lineRestrict_trailing_eq c (hsf tf) hcf
  obtain ⟨hQne,hQt⟩ := lineRestrict_trailing_eq c (hsq kq) hcq
  -- the common factor along the line
  have hH := natTrailingDegree_prod_of_ne_zero N (fun j => lineRestrict c (ch (ell j)))
    (fun j _ => (lineRestrict_groupForm P (hLin j) c (hcl j)).1)
  have hHt : (∑ j ∈ N, (lineRestrict c (ch (ell j))).natTrailingDegree) =
      (N.filter (fun j => MvPolynomial.eval x (ell j) = 0)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    exact (lineRestrict_groupForm P (hLin j) c (hcl j)).2
  have hLH : lineRestrict c (ch h) = Polynomial.C c0 * ∏ j ∈ N, lineRestrict c (ch (ell j)) := by
    rw [hh,map_mul,map_mul,map_prod,map_prod]
    simp [ch,chartAt,lineRestrict]
  have hHne : lineRestrict c (ch h) ≠ 0 := by
    rw [hLH]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hH.1
  have hHdeg : (lineRestrict c (ch h)).natTrailingDegree =
      (N.filter (fun j => MvPolynomial.eval x (ell j) = 0)).card := by
    rw [hLH,Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hc0) hH.1,
      Polynomial.natTrailingDegree_C,zero_add,hH.2,hHt]
  -- the cleared entry along the line
  have hK : lineRestrict c (ch (galeClearedMatrix g ell G Fm tf kq)) =
      lineRestrict c (ch h) * lineRestrict c (ch (f tf)) * lineRestrict c (ch (q kq)) := by
    rw [hEq]; simp only [map_mul]
  have hKne : lineRestrict c (ch (galeClearedMatrix g ell G Fm tf kq)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero (mul_ne_zero hHne hFne) hQne
  have hKdeg : (lineRestrict c (ch (galeClearedMatrix g ell G Fm tf kq))).natTrailingDegree =
      (N.filter (fun j => MvPolynomial.eval x (ell j) = 0)).card + sf + sq := by
    rw [hK,Polynomial.natTrailingDegree_mul (mul_ne_zero hHne hFne) hQne,
      Polynomial.natTrailingDegree_mul hHne hFne,hHdeg,hFt,hQt]
  -- lower bound from the explicit form of the entry
  let Z := Finset.univ.filter (fun j => MvPolynomial.eval x (ell j) = 0)
  have hHighK : HighOrder (ch (galeClearedMatrix g ell G Fm tf kq)) (Z.card - 1) := by
    simp only [galeClearedMatrix,map_sum,map_mul]
    apply highOrder_sum
    intro i _
    rw [map_prod]
    rw [mul_comm]
    apply highOrder_mul_left
    apply highOrder_mono (highOrder_prod_count _ _)
    have hsub : Z.erase (g i) ⊆ (Finset.univ.erase (g i)).filter
        (fun j => HighOrder (ch (ell j)) 1) := by
      intro j hj
      obtain ⟨hji,hjZ⟩ := Finset.mem_erase.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,?_⟩
      obtain ⟨d,hd⟩ := eq_linForm_of_isHomogeneous_one (hLin j)
      have hz := (Finset.mem_filter.mp hjZ).2
      rw [hd] at hz ⊢
      rw [eval_linForm] at hz
      exact highOrder_chart_linForm_of_vanish hz
    have := Finset.card_le_card hsub
    have h2 : Z.card - 1 ≤ (Z.erase (g i)).card := by
      by_cases hgi : g i ∈ Z
      · rw [Finset.card_erase_of_mem hgi]
      · rw [Finset.erase_eq_of_notMem hgi]; omega
    omega
  have hLow := lineRestrict_trailing_ge c hHighK hKne
  rw [hKdeg] at hLow
  have hSplit : (N.filter (fun j => MvPolynomial.eval x (ell j) = 0)).card + pX = Z.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Z) (fun j => j ∈ N)
    have e1 : Z.filter (fun j => j ∈ N) = N.filter (fun j => MvPolynomial.eval x (ell j) = 0) := by
      ext j; simp [Z,and_comm]
    have e2 : Z.filter (fun j => j ∉ N) =
        Finset.univ.filter (fun j => j ∉ N ∧ MvPolynomial.eval x (ell j) = 0) := by
      ext j; simp [Z,and_comm]
    rw [e1,e2] at h1
    exact h1
  omega

end OctonionRank
