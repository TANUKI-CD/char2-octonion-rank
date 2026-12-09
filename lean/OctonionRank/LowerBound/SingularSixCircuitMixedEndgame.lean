import OctonionRank.LowerBound.SingularSixCircuitPoleBound

/-! Pure combinatorics of the mixed-rank endgame. Twelve local labels fall into groups of
proportional restricted forms; each group carries a second-input defect `lB` and an output
defect `lC` with `lB + lC ≤ |J| ≤ lB + lC + 1`, and it is a pole line exactly when the upper
bound is attained. Points of the plane carry the groups vanishing there and the two base orders
of the graded pole bound. In both the six-term and the four-term case of the missing second
line, the pole-line charges exceed the bound from the two quotient dimensions. -/

namespace OctonionRank

open scoped Classical

/-- The bound on the total pole charge coming from the two quotient dimensions of the graded
pole bound with ranks `7` and `8`, after the defects `a` and `b`. -/
def mixedChargeBound (a b : ℕ) : ℕ :=
  ((5 - a) * (5 - a) + (5 - a) + 2) / 2 + ((6 - b) * (6 - b) + (6 - b) + 2) / 2

/-- Combinatorial data of the local group lines in the mixed-rank case. -/
structure MixedLines (γ β : Type*) where
  /-- The groups. -/
  G : Finset γ
  /-- Group sizes. -/
  n : γ → ℕ
  /-- Second-input defects. -/
  lB : γ → ℕ
  /-- Output defects. -/
  lC : γ → ℕ
  /-- The chosen points. -/
  X : Finset β
  /-- The groups vanishing at a point. -/
  V : β → Finset γ
  /-- First base orders. -/
  sB : β → ℕ
  /-- Second base orders. -/
  sC : β → ℕ
  V_sub : ∀ x ∈ X, V x ⊆ G
  sum_n : ∑ J ∈ G, n J = 12
  n_pos : ∀ J ∈ G, 1 ≤ n J
  loss : ∀ J ∈ G, lB J + lC J ≤ n J ∧ n J ≤ lB J + lC J + 1
  sumB : ∑ J ∈ G, lB J ≤ 5
  sumC : ∑ J ∈ G, lC J ≤ 6
  unique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (V x ∩ V y).card ≤ 1
  meet : ∀ J ∈ G, ∀ K ∈ G, J ≠ K → ∃ x ∈ X, J ∈ V x ∧ K ∈ V x
  count : ∀ x ∈ X, ((V x).filter (fun J => lB J + lC J + 1 = n J)).card ≤ sB x + sC x + 1
  orderB : (∑ x ∈ X, (sB x + 1).choose 2) * 2 ≤
    (5 - ∑ J ∈ G, lB J) * (5 - ∑ J ∈ G, lB J) + (5 - ∑ J ∈ G, lB J) + 2
  orderC : (∑ x ∈ X, (sC x + 1).choose 2) * 2 ≤
    (6 - ∑ J ∈ G, lC J) * (6 - ∑ J ∈ G, lC J) + (6 - ∑ J ∈ G, lC J) + 2

namespace MixedLines

variable {γ β : Type*} (A : MixedLines γ β)

/-- The pole groups. -/
def poles : Finset γ := A.G.filter (fun J => A.lB J + A.lC J + 1 = A.n J)

/-- The pole groups vanishing at a point. -/
def T (x : β) : Finset γ := (A.V x).filter (fun J => A.lB J + A.lC J + 1 = A.n J)

/-- The number of labels vanishing at a point. -/
def mult (x : β) : ℕ := ∑ J ∈ A.V x, A.n J

/-- Total second-input defect. -/
def aB : ℕ := ∑ J ∈ A.G, A.lB J

/-- Total output defect. -/
def aC : ℕ := ∑ J ∈ A.G, A.lC J

/-- Total pole charge of the chosen points. -/
def charge : ℕ := ∑ x ∈ A.X, poleBaseLengthCharge (A.T x).card

theorem poles_card : A.poles.card + A.aB + A.aC = 12 := by
  have h : ∀ J ∈ A.G, A.n J = A.lB J + A.lC J +
      (if A.lB J + A.lC J + 1 = A.n J then 1 else 0) := by
    intro J hJ
    have := A.loss J hJ
    split_ifs with h <;> omega
  have hs := Finset.sum_congr rfl h
  rw [A.sum_n, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole] at hs
  simp only [Nat.cast_id] at hs
  unfold poles aB aC
  omega

theorem T_sub {x : β} (hx : x ∈ A.X) : A.T x ⊆ A.poles := by
  intro J hJ
  rw [T, Finset.mem_filter] at hJ
  exact Finset.mem_filter.mpr ⟨A.V_sub x hx hJ.1, hJ.2⟩

theorem T_unique : ∀ x ∈ A.X, ∀ y ∈ A.X, x ≠ y → (A.T x ∩ A.T y).card ≤ 1 := by
  intro x hx y hy hxy
  refine le_trans (Finset.card_le_card ?_) (A.unique x hx y hy hxy)
  intro J hJ
  simp only [T, Finset.mem_inter, Finset.mem_filter] at hJ ⊢
  exact ⟨hJ.1.1, hJ.2.1⟩

theorem T_meet : ∀ J ∈ A.poles, ∀ K ∈ A.poles, J ≠ K → ∃ x ∈ A.X, J ∈ A.T x ∧ K ∈ A.T x := by
  intro J hJ K hK hJK
  rw [poles, Finset.mem_filter] at hJ hK
  obtain ⟨x, hx, hJx, hKx⟩ := A.meet J hJ.1 K hK.1 hJK
  exact ⟨x, hx, Finset.mem_filter.mpr ⟨hJx, hJ.2⟩, Finset.mem_filter.mpr ⟨hKx, hK.2⟩⟩

theorem card_T_le_sum {x : β} (hx : x ∈ A.X) : (A.T x).card ≤ ∑ J ∈ A.T x, A.n J := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun J hJ => A.n_pos J (A.V_sub x hx (Finset.mem_filter.mp hJ).1))

theorem sum_T_le_mult (x : β) : ∑ J ∈ A.T x, A.n J ≤ A.mult x :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem mult_pair {x : β} {J K : γ} (hJ : J ∈ A.V x) (hK : K ∈ A.V x) (hJK : J ≠ K) :
    A.n J + A.n K ≤ A.mult x := by
  rw [← Finset.sum_pair hJK]
  apply Finset.sum_le_sum_of_subset
  intro L hL
  rw [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl <;> assumption

theorem sum_eq_card_of_le_one (f : γ → ℕ) (hf : ∀ J ∈ A.G, f J ≤ 1) :
    ∑ J ∈ A.G, f J = (A.G.filter (fun J => f J = 1)).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun J hJ => by have := hf J hJ; split_ifs with h <;> omega)

/-- The charge is at most the bound from the two quotient dimensions. -/
theorem charge_upper (h6 : ∀ x ∈ A.X, (A.T x).card ≤ 6) : A.charge ≤ mixedChargeBound A.aB A.aC := by
  have h1 : A.charge ≤ ∑ x ∈ A.X, (A.sB x + 1).choose 2 + ∑ x ∈ A.X, (A.sC x + 1).choose 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x hx => pole_charge_le_orders _ _ _ (h6 x hx) (A.count x hx))
  have hB : ∑ x ∈ A.X, (A.sB x + 1).choose 2 ≤ ((5 - A.aB) * (5 - A.aB) + (5 - A.aB) + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr A.orderB
  have hC : ∑ x ∈ A.X, (A.sC x + 1).choose 2 ≤ ((6 - A.aC) * (6 - A.aC) + (6 - A.aC) + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr A.orderC
  unfold mixedChargeBound
  omega

theorem charge_sixfold {q : β} (hq : q ∈ A.X) (h6 : (A.T q).card = 6) :
    9 + 6 * (A.poles.card - 6) ≤ A.charge :=
  pole_charge_lower_with_sixfold A.X A.poles A.T (fun _ hx => A.T_sub hx) A.T_unique A.T_meet q hq h6

theorem charge_two_thirds (h5 : ∀ x ∈ A.X, (A.T x).card ≤ 5) :
    2 * Nat.choose A.poles.card 2 ≤
      3 * A.charge + 2 * (A.X.filter (fun x => (A.T x).card = 5)).card :=
  pole_charge_two_thirds A.X A.poles A.T (fun _ hx => A.T_sub hx) A.T_unique A.T_meet h5

theorem charge_along {R : Finset γ} (hR : R ⊆ A.poles)
    (hTwo : ∀ x ∈ A.X, (A.T x ∩ R).card ≤ 1 ∨ ((A.T x ∩ R).card = 2 ∧ (A.T x \ R).card = 0)) :
    R.card * (A.poles \ R).card + Nat.choose R.card 2 ≤ A.charge :=
  pole_charge_lower_along_lines A.X A.poles R A.T hR (fun _ hx => A.T_sub hx) A.T_unique A.T_meet hTwo

/-- Fivefold points through a fixed pole line use four further pole lines each. -/
theorem five_through_line {J : γ} (hJ : J ∈ A.poles) :
    4 * (A.X.filter (fun x => (A.T x).card = 5 ∧ J ∈ A.T x)).card + 1 ≤ A.poles.card := by
  have hJs : ({J} : Finset γ) ⊆ A.poles := Finset.singleton_subset_iff.mpr hJ
  have hc := pole_cross_pairs_counted A.X A.poles {J} A.T hJs (fun _ hx => A.T_sub hx)
    A.T_unique A.T_meet
  rw [Finset.card_sdiff_of_subset hJs, Finset.card_singleton] at hc
  have hle : 4 * (A.X.filter (fun x => (A.T x).card = 5 ∧ J ∈ A.T x)).card ≤
      ∑ x ∈ A.X, (A.T x ∩ {J}).card * (A.T x \ {J}).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not A.X (fun x => (A.T x).card = 5 ∧ J ∈ A.T x)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨-, h5, hJx⟩ := Finset.mem_filter.mp hx
    have hJx' : ({J} : Finset γ) ⊆ A.T x := Finset.singleton_subset_iff.mpr hJx
    have h1 : A.T x ∩ {J} = {J} := Finset.inter_eq_right.mpr hJx'
    have h2 : (A.T x \ {J}).card = 4 := by
      rw [Finset.card_sdiff_of_subset hJx', h5, Finset.card_singleton]
    rw [h1, h2, Finset.card_singleton]; norm_num
  have hp : 1 ≤ A.poles.card := Finset.card_pos.mpr ⟨J, hJ⟩
  omega

/-- Six-term case of the missing second line. -/
theorem mixed_six_lines_false
    (hB1 : ∀ J ∈ A.G, A.lB J ≤ 1) (hC1 : ∀ J ∈ A.G, A.lC J ≤ 1)
    (hsingle : ∀ J ∈ A.G, A.n J = 1 → A.lB J = 0 ∧ A.lC J = 0)
    (hGpair : ∀ J ∈ A.G, ∀ K ∈ A.G, J ≠ K → A.lB J = 1 → A.lB K = 1 → 6 ≤ A.n J + A.n K)
    (hFpair : ∀ J ∈ A.G, ∀ K ∈ A.G, J ≠ K → A.lC J = 1 → A.lC K = 1 → 6 ≤ A.n J + A.n K)
    (hG3 : (A.G.filter (fun J => A.lB J = 1)).card ≤ 3)
    (hm : ∀ x ∈ A.X, A.mult x ≤ 6 ∧ A.mult x ≠ 5) : False := by
  have hT6 : ∀ x ∈ A.X, (A.T x).card ≤ 6 := fun x hx =>
    (A.card_T_le_sum hx).trans ((A.sum_T_le_mult x).trans (hm x hx).1)
  have hup := A.charge_upper hT6
  have hpc := A.poles_card
  have hBc : A.aB = (A.G.filter (fun J => A.lB J = 1)).card := A.sum_eq_card_of_le_one A.lB hB1
  have hCc : A.aC = (A.G.filter (fun J => A.lC J = 1)).card := A.sum_eq_card_of_le_one A.lC hC1
  by_cases ht : ∃ J0 ∈ A.G, A.n J0 = 3
  · obtain ⟨J0, hJ0, hn0⟩ := ht
    have hl0 := A.loss J0 hJ0
    have hb0 := hB1 J0 hJ0
    have hc0 := hC1 J0 hJ0
    -- every group is a singleton without defects or a triple with both defects
    have htype : ∀ J ∈ A.G, (A.n J = 1 ∧ A.lB J = 0 ∧ A.lC J = 0) ∨
        (A.n J = 3 ∧ A.lB J = 1 ∧ A.lC J = 1) := by
      intro J hJ
      have hl := A.loss J hJ
      have hb := hB1 J hJ
      have hc := hC1 J hJ
      have hp := A.n_pos J hJ
      by_cases h1 : A.n J = 1
      · exact Or.inl ⟨h1, hsingle J hJ h1⟩
      by_cases h2 : A.n J = 2
      · exfalso
        have hne : J0 ≠ J := fun h => by rw [h] at hn0; omega
        by_cases hbJ : A.lB J = 1
        · have := hGpair J0 hJ0 J hJ hne (by omega) hbJ; omega
        · have := hFpair J0 hJ0 J hJ hne (by omega) (by omega); omega
      · right; omega
    set R := A.G.filter (fun J => A.n J = 3) with hR
    have hRB : A.G.filter (fun J => A.lB J = 1) = R :=
      Finset.filter_congr (fun J hJ => by rcases htype J hJ with h | h <;> omega)
    have hRC : A.G.filter (fun J => A.lC J = 1) = R :=
      Finset.filter_congr (fun J hJ => by rcases htype J hJ with h | h <;> omega)
    have hpolesG : A.poles = A.G :=
      Finset.filter_true_of_mem (fun J hJ => by rcases htype J hJ with h | h <;> omega)
    have hR1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨J0, Finset.mem_filter.mpr ⟨hJ0, hn0⟩⟩
    have hR3 : R.card ≤ 3 := hRB ▸ hG3
    rw [hRB] at hBc
    rw [hRC] at hCc
    have hmult : ∀ x ∈ A.X, A.mult x = 3 * (A.T x ∩ R).card + (A.T x \ R).card ∧
        (A.T x).card = (A.T x ∩ R).card + (A.T x \ R).card := by
      intro x hx
      have hTV : A.T x = A.V x := Finset.filter_true_of_mem
        (fun J hJ => by rcases htype J (A.V_sub x hx hJ) with h | h <;> omega)
      refine ⟨?_, ?_⟩
      · unfold mult
        rw [← hTV, ← Finset.sum_inter_add_sum_sdiff (A.T x) R A.n]
        have e1 : ∑ J ∈ A.T x ∩ R, A.n J = ∑ J ∈ A.T x ∩ R, 3 :=
          Finset.sum_congr rfl (fun J hJ => (Finset.mem_filter.mp (Finset.mem_inter.mp hJ).2).2)
        have e2 : ∑ J ∈ A.T x \ R, A.n J = ∑ J ∈ A.T x \ R, 1 := by
          apply Finset.sum_congr rfl
          intro J hJ
          obtain ⟨hJT, hJR⟩ := Finset.mem_sdiff.mp hJ
          have hJG : J ∈ A.G := A.V_sub x hx (hTV ▸ hJT)
          rcases htype J hJG with h | h
          · exact h.1
          · exact absurd (Finset.mem_filter.mpr ⟨hJG, h.1⟩) hJR
        rw [e1, e2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      · have := Finset.card_sdiff_add_card_inter (A.T x) R
        omega
    have hp : A.poles.card = 12 - 2 * R.card := by omega
    have hPR : R ⊆ A.poles := hpolesG ▸ Finset.filter_subset _ _
    rw [hBc, hCc] at hup
    rcases (show R.card = 1 ∨ R.card = 2 ∨ R.card = 3 by omega) with h1 | h1 | h1
    rotate_right
    · -- three triples: count crossings along the triple lines
      have hTwo : ∀ x ∈ A.X, (A.T x ∩ R).card ≤ 1 ∨
          ((A.T x ∩ R).card = 2 ∧ (A.T x \ R).card = 0) := by
        intro x hx
        obtain ⟨e1, e2⟩ := hmult x hx
        have := hm x hx
        omega
      have hlow := A.charge_along hPR hTwo
      rw [Finset.card_sdiff_of_subset hPR, hp, h1] at hlow
      rw [h1] at hup
      norm_num [mixedChargeBound, Nat.choose_two_right] at hup hlow
      omega
    all_goals
      have hlow : 9 + 6 * (A.poles.card - 6) ≤ A.charge ∨
          2 * Nat.choose A.poles.card 2 ≤ 3 * A.charge := by
        by_cases h6 : ∃ q ∈ A.X, (A.T q).card = 6
        · obtain ⟨q, hq, h6⟩ := h6
          exact Or.inl (A.charge_sixfold hq h6)
        · push Not at h6
          have h5 : ∀ x ∈ A.X, (A.T x).card ≤ 5 := fun x hx => by
            have := hT6 x hx; have := h6 x hx; omega
          have h0 : (A.X.filter (fun x => (A.T x).card = 5)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx h5'
            obtain ⟨e1, e2⟩ := hmult x hx
            have := hm x hx
            omega
          have := A.charge_two_thirds h5
          exact Or.inr (by omega)
      rw [hp, h1] at hlow
      rw [h1] at hup
      norm_num [mixedChargeBound, Nat.choose_two_right] at hup hlow
      omega
  · push Not at ht
    have hn2 : ∀ J ∈ A.G, A.n J ≤ 2 := fun J hJ => by
      have := A.loss J hJ; have := hB1 J hJ; have := hC1 J hJ; have := ht J hJ; omega
    have hB1' : A.aB ≤ 1 := by
      rw [hBc, Finset.card_le_one]
      intro J hJ K hK
      by_contra hJK
      rw [Finset.mem_filter] at hJ hK
      have := hGpair J hJ.1 K hK.1 hJK hJ.2 hK.2
      have := hn2 J hJ.1; have := hn2 K hK.1; omega
    have hC1' : A.aC ≤ 1 := by
      rw [hCc, Finset.card_le_one]
      intro J hJ K hK
      by_contra hJK
      rw [Finset.mem_filter] at hJ hK
      have := hFpair J hJ.1 K hK.1 hJK hJ.2 hK.2
      have := hn2 J hJ.1; have := hn2 K hK.1; omega
    -- nonpoles are doubles
    have hnp : ∀ J ∈ A.G, ¬ (A.lB J + A.lC J + 1 = A.n J) → A.n J = 2 := by
      intro J hJ hJp
      have := A.loss J hJ; have := hn2 J hJ; have := A.n_pos J hJ
      by_contra h2
      have h1 : A.n J = 1 := by omega
      have := hsingle J hJ h1; omega
    set D := A.poles.filter (fun J => A.n J = 2) with hD
    have hDcard : D.card ≤ A.aB + A.aC := by
      calc D.card = ∑ J ∈ D, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ J ∈ D, (A.lB J + A.lC J) := Finset.sum_le_sum (fun J hJ => by
            simp only [hD, poles, Finset.mem_filter] at hJ; omega)
        _ ≤ ∑ J ∈ A.G, (A.lB J + A.lC J) := Finset.sum_le_sum_of_subset
            (fun J hJ => (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).1)
        _ = A.aB + A.aC := Finset.sum_add_distrib
    -- a fivefold point contains a pole double
    have hfive : ∀ x ∈ A.X, (A.T x).card = 5 → ∃ J ∈ D, J ∈ A.T x := by
      intro x hx h5
      by_contra hno
      push Not at hno
      have hs1 : ∑ J ∈ A.T x, A.n J = 5 := by
        rw [← h5, Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl
        intro J hJ
        have hJG := A.V_sub x hx (Finset.mem_filter.mp hJ).1
        have := hn2 J hJG; have := A.n_pos J hJG
        by_contra h
        exact hno J (Finset.mem_filter.mpr ⟨A.T_sub hx hJ, by omega⟩) hJ
      have hs2 : ∑ J ∈ (A.V x).filter (fun J => ¬ (A.lB J + A.lC J + 1 = A.n J)), A.n J =
          2 * ((A.V x).filter (fun J => ¬ (A.lB J + A.lC J + 1 = A.n J))).card := by
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J hJ
        obtain ⟨hJV, hJp⟩ := Finset.mem_filter.mp hJ
        rw [hnp J (A.V_sub x hx hJV) hJp]; rfl
      have hsplit := Finset.sum_filter_add_sum_filter_not (A.V x)
        (fun J => A.lB J + A.lC J + 1 = A.n J) A.n
      change ∑ J ∈ A.T x, A.n J + _ = A.mult x at hsplit
      have := hm x hx
      omega
    have hY : ∀ J ∈ D, (A.X.filter (fun x => (A.T x).card = 5 ∧ J ∈ A.T x)).card ≤ 2 := by
      intro J hJ
      have := A.five_through_line (Finset.mem_filter.mp hJ).1
      omega
    have hFive : (A.X.filter (fun x => (A.T x).card = 5)).card ≤ 2 * (A.aB + A.aC) := by
      calc _ ≤ (D.biUnion (fun J => A.X.filter (fun x => (A.T x).card = 5 ∧ J ∈ A.T x))).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨hxX, h5⟩ := Finset.mem_filter.mp hx
            obtain ⟨J, hJD, hJx⟩ := hfive x hxX h5
            exact Finset.mem_biUnion.mpr ⟨J, hJD, Finset.mem_filter.mpr ⟨hxX, h5, hJx⟩⟩
        _ ≤ ∑ J ∈ D, (A.X.filter (fun x => (A.T x).card = 5 ∧ J ∈ A.T x)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ J ∈ D, 2 := Finset.sum_le_sum hY
        _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * (A.aB + A.aC) := by omega
    have hlow : 9 + 6 * (A.poles.card - 6) ≤ A.charge ∨
        2 * Nat.choose A.poles.card 2 ≤ 3 * A.charge + 4 * (A.aB + A.aC) := by
      by_cases h6 : ∃ q ∈ A.X, (A.T q).card = 6
      · obtain ⟨q, hq, h6⟩ := h6
        exact Or.inl (A.charge_sixfold hq h6)
      · push Not at h6
        have h5 : ∀ x ∈ A.X, (A.T x).card ≤ 5 := fun x hx => by
          have := hT6 x hx; have := h6 x hx; omega
        have := A.charge_two_thirds h5
        exact Or.inr (by omega)
    have hp : A.poles.card = 12 - A.aB - A.aC := by omega
    rcases (show A.aB = 0 ∨ A.aB = 1 by omega) with hb | hb <;>
    rcases (show A.aC = 0 ∨ A.aC = 1 by omega) with hc | hc <;>
    · rw [hb, hc] at hp hup hlow
      rw [hp] at hlow
      norm_num [mixedChargeBound, Nat.choose_two_right] at hup hlow
      omega

/-- Four-term case of the missing second line. -/
theorem mixed_four_lines_false
    (hB1 : ∀ J ∈ A.G, A.lB J ≤ 1)
    (hsingle : ∀ J ∈ A.G, A.n J = 1 → A.lB J = 0)
    (hC0 : ∀ J ∈ A.G, A.n J ≤ 2 → A.lC J = 0)
    (hm : ∀ x ∈ A.X, A.mult x ≤ 3) : False := by
  have hT3 : ∀ x ∈ A.X, (A.T x).card ≤ 3 := fun x hx =>
    (A.card_T_le_sum hx).trans ((A.sum_T_le_mult x).trans (hm x hx))
  have hup := A.charge_upper (fun x hx => (hT3 x hx).trans (by norm_num))
  have hpc := A.poles_card
  have hn2 : ∀ J ∈ A.G, A.n J ≤ 2 := by
    intro J hJ
    by_contra h3
    by_cases hK : ∃ K ∈ A.G, K ≠ J
    · obtain ⟨K, hK, hKJ⟩ := hK
      obtain ⟨x, hx, hJx, hKx⟩ := A.meet J hJ K hK hKJ.symm
      have := A.mult_pair hJx hKx hKJ.symm
      have := hm x hx
      have := A.n_pos K hK
      omega
    · push Not at hK
      have hG : A.G = {J} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hJ, hK⟩
      have hs := A.sum_n
      rw [hG, Finset.sum_singleton] at hs
      have hl := A.loss J hJ
      have hb := hB1 J hJ
      have hc : A.lC J ≤ ∑ K ∈ A.G, A.lC K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hJ
      have := A.sumC
      omega
  have haC : A.aC = 0 := Finset.sum_eq_zero (fun J hJ => hC0 J hJ (hn2 J hJ))
  have hBc : A.aB = (A.G.filter (fun J => A.lB J = 1)).card := A.sum_eq_card_of_le_one A.lB hB1
  have haB : A.aB ≤ 1 := by
    rw [hBc, Finset.card_le_one]
    intro J hJ K hK
    by_contra hJK
    rw [Finset.mem_filter] at hJ hK
    obtain ⟨x, hx, hJx, hKx⟩ := A.meet J hJ.1 K hK.1 hJK
    have := A.mult_pair hJx hKx hJK
    have := hm x hx
    have h1 : A.n J ≠ 1 := fun h => by have := hsingle J hJ.1 h; omega
    have h2 : A.n K ≠ 1 := fun h => by have := hsingle K hK.1 h; omega
    have := A.n_pos J hJ.1
    have := A.n_pos K hK.1
    omega
  have h5 : ∀ x ∈ A.X, (A.T x).card ≤ 5 := fun x hx => (hT3 x hx).trans (by norm_num)
  have h0 : (A.X.filter (fun x => (A.T x).card = 5)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h
    have := hT3 x hx
    omega
  have hlow := A.charge_two_thirds h5
  rw [h0] at hlow
  have hp : A.poles.card = 12 - A.aB := by omega
  rcases (show A.aB = 0 ∨ A.aB = 1 by omega) with hb | hb <;>
  · rw [hb] at hp hup
    rw [haC] at hup
    rw [hp] at hlow
    norm_num [mixedChargeBound, Nat.choose_two_right] at hup hlow
    omega

end MixedLines

end OctonionRank
