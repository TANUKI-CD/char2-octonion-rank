import OctonionRank.LowerBound.SingularSixCircuitPoleBound

/-! Charge lower bounds for arrangements of nine, ten, or eleven lines in which at most seven
lines pass through a point. Points carry the charges `⌊m²/4⌋` of their multiplicities `m`. The
bounds are 23, 28, and 33. The argument writes five times the charge as three times the number of
line pairs plus an excess, which is negative only at sevenfold points. -/

namespace OctonionRank

section Arrangement

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (L : Finset α) (X : Finset β) (T : β → Finset α)

/-- Excess of five charges over three pair counts. -/
def chargeExcess (m : ℕ) : ℤ := 5 * (poleBaseLengthCharge m : ℤ) - 3 * (m.choose 2 : ℤ)

theorem chargeExcess_ge_neg_three {m : ℕ} (hm : m ≤ 7) : -3 ≤ chargeExcess m := by
  interval_cases m <;> decide

theorem chargeExcess_nonneg {m : ℕ} (hm : m ≤ 6) : 0 ≤ chargeExcess m := by
  interval_cases m <;> decide

theorem chargeExcess_pos {m : ℕ} (h2 : 2 ≤ m) (h4 : m ≤ 4) : 1 ≤ chargeExcess m := by
  interval_cases m <;> decide

theorem chargeExcess_line {m : ℕ} (h4 : m ≤ 4) : (m : ℤ) - 1 ≤ 3 * chargeExcess m := by
  interval_cases m <;> decide

theorem chargeExcess_eq_zero {m : ℕ} (hm : m ≤ 6) (h : chargeExcess m = 0) :
    m = 0 ∨ m = 1 ∨ m = 5 ∨ m = 6 := by
  interval_cases m <;> revert h <;> decide

variable {L X T}
variable (hSub : ∀ x ∈ X, T x ⊆ L)
  (hU : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
  (hM : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x)
include hSub hU hM

theorem five_charge_eq :
    5 * (∑ x ∈ X, (poleBaseLengthCharge (T x).card : ℤ)) =
      3 * (L.card.choose 2 : ℤ) + ∑ x ∈ X, chargeExcess (T x).card := by
  have h := pole_line_pairs_counted_at_their_intersection X L T hSub hU hM
  have h' : (∑ x ∈ X, ((T x).card.choose 2 : ℤ)) = (L.card.choose 2 : ℤ) := by exact_mod_cast h
  rw [← h']
  simp only [chargeExcess, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by omega)

omit hU hM in
theorem union_card_le {x y : β} (hx : x ∈ X) (hy : y ∈ X) :
    (T x ∪ T y).card ≤ L.card := Finset.card_le_card (Finset.union_subset (hSub x hx) (hSub y hy))

omit hM in
theorem two_points_card {x y : β} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    (T x).card + (T y).card ≤ L.card + 1 := by
  have h1 := Finset.card_union_add_card_inter (T x) (T y)
  have h2 := union_card_le hSub hx hy
  have h3 := hU x hx y hy hxy
  omega

/-- The points on a line partition the other lines. -/
theorem line_partition {l : α} (hl : l ∈ L) :
    ∑ y ∈ X.filter (fun y => l ∈ T y), ((T y).card - 1) = L.card - 1 := by
  classical
  have hU' : (X.filter (fun y => l ∈ T y)).biUnion (fun y => (T y).erase l) = L.erase l := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨y, ⟨hy, _⟩, hbl, hb⟩; exact ⟨hbl, hSub y hy hb⟩
    · rintro ⟨hbl, hb⟩
      obtain ⟨y, hy, h1, h2⟩ := hM l hl b hb (Ne.symm hbl)
      exact ⟨y, ⟨hy, h1⟩, hbl, h2⟩
  have hdisj : ∀ y ∈ X.filter (fun y => l ∈ T y), ∀ z ∈ X.filter (fun y => l ∈ T y), y ≠ z →
      Disjoint ((T y).erase l) ((T z).erase l) := by
    intro y hy z hz hyz
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨hy, hly⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz, hlz⟩ := Finset.mem_filter.mp hz
    have hsub : ({l, b} : Finset α) ⊆ T y ∩ T z := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hly, hlz⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hb, Finset.mem_of_mem_erase hb'⟩
    have := (Finset.card_le_card hsub).trans (hU y hy z hz hyz)
    rw [Finset.card_pair (Ne.symm (Finset.ne_of_mem_erase hb))] at this
    omega
  have h := Finset.card_biUnion hdisj
  rw [hU', Finset.card_erase_of_mem hl] at h
  rw [h]
  exact Finset.sum_congr rfl (fun y hy => by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hy).2])

/-- A line off a point meets the lines through it at distinct points of bounded multiplicity. -/
theorem fan_points {x0 : β} (hx0 : x0 ∈ X) {l : α} (hl : l ∈ L) (hlx : l ∉ T x0) :
    ∃ Y0 ⊆ X, x0 ∉ Y0 ∧ Y0.card = (T x0).card ∧
      ∀ y ∈ Y0, 2 ≤ (T y).card ∧ (T y).card + (T x0).card ≤ L.card + 1 := by
  classical
  have hch : ∀ a ∈ T x0, ∃ y ∈ X, a ∈ T y ∧ l ∈ T y := by
    intro a ha
    exact hM a (hSub x0 hx0 ha) l hl (fun h => hlx (h ▸ ha))
  have : Nonempty β := ⟨x0⟩
  choose! f hfX hfa hfl using hch
  refine ⟨(T x0).image f, ?_, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact hfX a ha
  · intro h; obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h; exact hlx (he ▸ hfl a ha)
  · apply Finset.card_image_of_injOn
    intro a ha a' ha' he
    by_contra hne
    have hne0 : f a ≠ x0 := fun h => hlx (h ▸ hfl a ha)
    have hsub : ({a, a'} : Finset α) ⊆ T (f a) ∩ T x0 := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hfa c ha, ha⟩
      · exact Finset.mem_inter.mpr ⟨he ▸ hfa c ha', ha'⟩
    have := (Finset.card_le_card hsub).trans (hU _ (hfX a ha) x0 hx0 hne0)
    rw [Finset.card_pair hne] at this
    omega
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hne0 : f a ≠ x0 := fun h => hlx (h ▸ hfl a ha)
    constructor
    · have hsub : ({a, l} : Finset α) ⊆ T (f a) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hfa c ha
        · exact hfl a ha
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (fun h => hlx (by rw [← h]; exact ha))] at this
    · exact two_points_card hSub hU (hfX a ha) hx0 hne0

omit hM in
/-- At most one point has seven or more lines when there are at most twelve lines. -/
theorem sevenfold_unique (hL : L.card ≤ 12) {x y : β} (hx : x ∈ X) (hy : y ∈ X)
    (h7x : 7 ≤ (T x).card) (h7y : 7 ≤ (T y).card) : x = y := by
  by_contra hne
  have := two_points_card hSub hU hx hy hne
  omega

variable (h7 : ∀ x ∈ X, (T x).card ≤ 7)
include h7

theorem excess_sum_with_center (x0 : β) (hx0 : x0 ∈ X) (Y0 : Finset β) (hY0 : Y0 ⊆ X)
    (hx0Y : x0 ∉ Y0) (hnot7 : ∀ y ∈ X, y ≠ x0 → (T y).card ≤ 6) :
    chargeExcess (T x0).card + ∑ y ∈ Y0, chargeExcess (T y).card ≤
      ∑ x ∈ X, chargeExcess (T x).card := by
  classical
  have hsub : insert x0 Y0 ⊆ X := Finset.insert_subset hx0 hY0
  rw [← Finset.sum_insert (f := fun y => chargeExcess (T y).card) hx0Y]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro y hy hyn
  have hne : y ≠ x0 := fun h => hyn (h ▸ Finset.mem_insert_self _ _)
  exact chargeExcess_nonneg (hnot7 y hy hne)

theorem excess_ge_of_fan (hL : L.card ≤ 12) (x0 : β) (hx0 : x0 ∈ X) (hbig : 6 ≤ (T x0).card)
    (hlt : (T x0).card < L.card) (hfan : (T x0).card + 4 ≤ L.card + 1 + 4)
    (hsmall : L.card + 1 ≤ (T x0).card + 4) :
    chargeExcess (T x0).card + (T x0).card ≤ ∑ x ∈ X, chargeExcess (T x).card := by
  classical
  obtain ⟨l, hl, hlx⟩ : ∃ l ∈ L, l ∉ T x0 := by
    by_contra hc; push Not at hc
    have := Finset.card_le_card (show L ⊆ T x0 from hc)
    omega
  obtain ⟨Y0, hY0, hx0Y, hcard, hY⟩ := fan_points hSub hU hM hx0 hl hlx
  have hnot7 : ∀ y ∈ X, y ≠ x0 → (T y).card ≤ 6 := by
    intro y hy hne
    by_contra h
    have := two_points_card hSub hU hy hx0 hne
    omega
  have h := excess_sum_with_center hSub hU hM h7 x0 hx0 Y0 hY0 hx0Y hnot7
  have hpos : ∑ y ∈ Y0, (1 : ℤ) ≤ ∑ y ∈ Y0, chargeExcess (T y).card := by
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨h2, hb⟩ := hY y hy
    exact chargeExcess_pos h2 (by omega)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hpos
  linarith

/-- Eleven lines: total charge at least thirty-three. -/
theorem charge_eleven (hL : L.card = 11) : 33 ≤ ∑ x ∈ X, poleBaseLengthCharge (T x).card := by
  classical
  have h5 := five_charge_eq hSub hU hM
  have hex : -3 ≤ ∑ x ∈ X, chargeExcess (T x).card := by
    by_cases h : ∃ x0 ∈ X, (T x0).card = 7
    · obtain ⟨x0, hx0, h70⟩ := h
      have hnot7 : ∀ y ∈ X, y ≠ x0 → (T y).card ≤ 6 := by
        intro y hy hne
        by_contra hc
        exact hne (sevenfold_unique hSub hU (by omega) hy hx0 (by omega) (by omega))
      have := excess_sum_with_center hSub hU hM h7 x0 hx0 ∅ (Finset.empty_subset _)
        (Finset.notMem_empty _) hnot7
      rw [Finset.sum_empty, h70] at this
      have : chargeExcess 7 = -3 := by decide
      have : ((7 : ℕ) : ℤ) = 7 := by norm_num
      linarith
    · push Not at h
      have : (0 : ℤ) ≤ ∑ x ∈ X, chargeExcess (T x).card :=
        Finset.sum_nonneg (fun x hx => chargeExcess_nonneg (by have := h7 x hx; have := h x hx; omega))
      linarith
  rw [hL] at h5
  have : (Nat.choose 11 2 : ℤ) = 55 := by decide
  rw [this] at h5
  have : (33 : ℤ) ≤ ∑ x ∈ X, (poleBaseLengthCharge (T x).card : ℤ) := by linarith
  exact_mod_cast this

/-- Ten lines: total charge at least twenty-eight. -/
theorem charge_ten (hL : L.card = 10) : 28 ≤ ∑ x ∈ X, poleBaseLengthCharge (T x).card := by
  classical
  have h5 := five_charge_eq hSub hU hM
  have hex : 1 ≤ ∑ x ∈ X, chargeExcess (T x).card := by
    by_cases h : ∃ x0 ∈ X, (T x0).card = 7
    · obtain ⟨x0, hx0, h70⟩ := h
      have := excess_ge_of_fan hSub hU hM h7 (by omega) x0 hx0 (by omega) (by omega) (by omega)
        (by omega)
      rw [h70] at this
      have : chargeExcess 7 = -3 := by decide
      have : ((7 : ℕ) : ℤ) = 7 := by norm_num
      linarith
    · push Not at h
      have hnn : ∀ x ∈ X, 0 ≤ chargeExcess (T x).card :=
        fun x hx => chargeExcess_nonneg (by have := h7 x hx; have := h x hx; omega)
      by_contra hlt
      push Not at hlt
      have hzero : ∀ x ∈ X, chargeExcess (T x).card = 0 := by
        have hsum : ∑ x ∈ X, chargeExcess (T x).card = 0 := le_antisymm (by omega)
          (Finset.sum_nonneg hnn)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
      have hval : ∀ x ∈ X, (T x).card = 0 ∨ (T x).card = 1 ∨ (T x).card = 5 ∨ (T x).card = 6 :=
        fun x hx => chargeExcess_eq_zero (by have := h7 x hx; have := h x hx; omega) (hzero x hx)
      -- every line passes through a sixfold point
      have hsix : ∀ l ∈ L, ∃ y ∈ X, l ∈ T y ∧ (T y).card = 6 := by
        intro l hl
        by_contra hc
        push Not at hc
        have hp := line_partition hSub hU hM (X := X) hl
        rw [hL] at hp
        have hdiv : 4 ∣ ∑ y ∈ X.filter (fun y => l ∈ T y), ((T y).card - 1) := by
          apply Finset.dvd_sum
          intro y hy
          obtain ⟨hy, hly⟩ := Finset.mem_filter.mp hy
          rcases hval y hy with h0 | h1 | h5 | h6
          · simp [h0]
          · simp [h1]
          · simp [h5]
          · exact absurd h6 (hc y hy hly)
        rw [hp] at hdiv
        omega
      obtain ⟨l0, hl0⟩ : L.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨y0, hy0, -, h60⟩ := hsix l0 hl0
      have hall : L ⊆ T y0 := by
        intro l hl
        obtain ⟨y, hy, hly, h6⟩ := hsix l hl
        by_cases hyy : y = y0
        · exact hyy ▸ hly
        · have := two_points_card hSub hU hy hy0 hyy
          omega
      have := Finset.card_le_card hall
      omega
  rw [hL] at h5
  have : (Nat.choose 10 2 : ℤ) = 45 := by decide
  rw [this] at h5
  have : (28 : ℤ) ≤ ∑ x ∈ X, (poleBaseLengthCharge (T x).card : ℤ) := by linarith
  exact_mod_cast this

/-- Nine lines: total charge at least twenty-three. -/
theorem charge_nine (hL : L.card = 9) : 23 ≤ ∑ x ∈ X, poleBaseLengthCharge (T x).card := by
  classical
  have h5 := five_charge_eq hSub hU hM
  have hex : 3 ≤ ∑ x ∈ X, chargeExcess (T x).card := by
    by_cases h7' : ∃ x0 ∈ X, (T x0).card = 7
    · obtain ⟨x0, hx0, h70⟩ := h7'
      have := excess_ge_of_fan hSub hU hM h7 (by omega) x0 hx0 (by omega) (by omega) (by omega)
        (by omega)
      rw [h70] at this
      have : chargeExcess 7 = -3 := by decide
      have : ((7 : ℕ) : ℤ) = 7 := by norm_num
      linarith
    by_cases h6' : ∃ x0 ∈ X, (T x0).card = 6
    · obtain ⟨x0, hx0, h60⟩ := h6'
      have := excess_ge_of_fan hSub hU hM h7 (by omega) x0 hx0 (by omega) (by omega) (by omega)
        (by omega)
      rw [h60] at this
      have : chargeExcess 6 = 0 := by decide
      have : ((6 : ℕ) : ℤ) = 6 := by norm_num
      linarith
    push Not at h7' h6'
    have hle5 : ∀ x ∈ X, (T x).card ≤ 5 := by
      intro x hx; have := h7 x hx; have := h7' x hx; have := h6' x hx; omega
    have hnn : ∀ x ∈ X, 0 ≤ chargeExcess (T x).card :=
      fun x hx => chargeExcess_nonneg (by have := hle5 x hx; omega)
    by_cases h5' : ∃ x0 ∈ X, (T x0).card = 5
    · obtain ⟨x0, hx0, h50⟩ := h5'
      obtain ⟨l, hl, hlx⟩ : ∃ l ∈ L, l ∉ T x0 := by
        by_contra hc; push Not at hc
        have := Finset.card_le_card (show L ⊆ T x0 from hc)
        omega
      obtain ⟨Y0, hY0, hx0Y, hcard, hY⟩ := fan_points hSub hU hM hx0 hl hlx
      -- at most one other fivefold point
      have hfive := pole_arrangement_at_most_two_fivefold_points X L T (by omega) hSub hU
      have hY5 : (Y0.filter (fun y => (T y).card = 5)).card ≤ 1 := by
        have hsub : insert x0 (Y0.filter (fun y => (T y).card = 5)) ⊆ X.filter (fun x => (T x).card = 5) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_filter.mpr ⟨hx0, h50⟩
          · obtain ⟨hy0, hy5⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hY0 hy0, hy5⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => hx0Y (Finset.mem_filter.mp h).1)] at this
        omega
      have hrest : ((Y0.filter (fun y => ¬ (T y).card = 5)).card : ℤ) ≤
          ∑ y ∈ Y0.filter (fun y => ¬ (T y).card = 5), chargeExcess (T y).card := by
        have := Finset.sum_le_sum (s := Y0.filter (fun y => ¬ (T y).card = 5))
          (f := fun _ => (1 : ℤ)) (g := fun y => chargeExcess (T y).card) (by
            intro y hy
            obtain ⟨hy0, hy5⟩ := Finset.mem_filter.mp hy
            obtain ⟨h2, _⟩ := hY y hy0
            exact chargeExcess_pos h2 (by have := hle5 y (hY0 hy0); omega))
        simpa using this
      have hsplit := Finset.card_filter_add_card_filter_not (s := Y0) (fun y => (T y).card = 5)
      have hsub2 : Y0.filter (fun y => ¬ (T y).card = 5) ⊆ X := fun y hy => hY0 (Finset.mem_filter.mp hy).1
      have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun y hy _ => hnn y hy)
      have hc5 : ((Y0.filter (fun y => ¬ (T y).card = 5)).card : ℤ) ≥ 4 := by
        have : (Y0.filter (fun y => ¬ (T y).card = 5)).card ≥ 4 := by omega
        exact_mod_cast this
      linarith
    · push Not at h5'
      obtain ⟨l0, hl0⟩ : L.Nonempty := by rw [← Finset.card_pos]; omega
      have hp := line_partition hSub hU hM (X := X) hl0
      rw [hL] at hp
      have hcast : ((∑ y ∈ X.filter (fun y => l0 ∈ T y), ((T y).card - 1) : ℕ) : ℤ) =
          ∑ y ∈ X.filter (fun y => l0 ∈ T y), (((T y).card : ℤ) - 1) := by
        push_cast
        apply Finset.sum_congr rfl
        intro y hy
        have : 1 ≤ (T y).card := Finset.card_pos.mpr ⟨l0, (Finset.mem_filter.mp hy).2⟩
        omega
      have hline : (8 : ℤ) ≤ 3 * ∑ y ∈ X.filter (fun y => l0 ∈ T y), chargeExcess (T y).card := by
        rw [Finset.mul_sum]
        have : ((8 : ℕ) : ℤ) = ∑ y ∈ X.filter (fun y => l0 ∈ T y), (((T y).card : ℤ) - 1) := by
          rw [← hcast, hp]
        rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, this]
        apply Finset.sum_le_sum
        intro y hy
        have hyX := (Finset.mem_filter.mp hy).1
        exact chargeExcess_line (by have := hle5 y hyX; have := h5' y hyX; omega)
      have hsub : X.filter (fun y => l0 ∈ T y) ⊆ X := Finset.filter_subset _ _
      have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => hnn y hy)
      linarith
  rw [hL] at h5
  have : (Nat.choose 9 2 : ℤ) = 36 := by decide
  rw [this] at h5
  have : (23 : ℤ) ≤ ∑ x ∈ X, (poleBaseLengthCharge (T x).card : ℤ) := by linarith
  exact_mod_cast this

end Arrangement

end OctonionRank
