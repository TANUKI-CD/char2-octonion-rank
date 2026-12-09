import OctonionRank.LowerBound.SingularSixCircuitReduction
import OctonionRank.LowerBound.PoleIncidenceCharges
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

section GaleData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate vectors supported on a label set. -/
def labelSupported (J : Finset ι) : Submodule F (ι → F) where
  carrier := {u | ∀ i, i ∉ J → u i = 0}
  add_mem' hu hv i hi := by simp [hu i hi,hv i hi]
  zero_mem' i _ := rfl
  smul_mem' s u hu i hi := by simp [hu i hi]

/-- Evaluations of an output covector on the output coefficient vectors `C eᵢ`. -/
def outputEvaluation (C : (ι → F) →ₗ[F] Vec 8 F) : Vec 8 F →ₗ[F] (ι → F) where
  toFun z i := dot (C (Pi.single i 1)) z
  map_add' z w := by funext i; simp [dot,mul_add,Finset.sum_add_distrib]
  map_smul' s z := by
    funext i; simp only [dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Defect of the second-input side on a label set: second inputs whose label evaluations
are supported on the set, modulo the common kernel. -/
noncomputable def galeLossB (B : Vec 8 F →ₗ[F] (ι → F)) (J : Finset ι) : ℕ :=
  finrank F (B.range ⊓ labelSupported J : Submodule F (ι → F))

/-- Defect of the output side on a label set. -/
noncomputable def galeLossC (C : (ι → F) →ₗ[F] Vec 8 F) (J : Finset ι) : ℕ :=
  finrank F ((outputEvaluation C).range ⊓ labelSupported J : Submodule F (ι → F))

open Classical in
/-- Labels whose restricted first forms are proportional to that of `i`. -/
noncomputable def formGroup (α : ι → Vec 3 F →ₗ[F] F) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => ∃ s : F, α j = s • α i)

/-- The groups of proportional restricted first forms. -/
noncomputable def formGroups (α : ι → Vec 3 F →ₗ[F] F) : Finset (Finset ι) :=
  Finset.univ.image (formGroup α)

/-- A group line is a simple pole when its two defects leave exactly one extra rank. -/
def IsPoleGroup (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F) (J : Finset ι) : Prop :=
  galeLossB B J + galeLossC C J + 1 = J.card

open Classical in
/-- The number of pole lines through a point of the plane. -/
noncomputable def poleCountAt (α : ι → Vec 3 F →ₗ[F] F) (B : Vec 8 F →ₗ[F] (ι → F))
    (C : (ι → F) →ₗ[F] Vec 8 F) (x : Vec 3 F) : ℕ :=
  ((formGroups α).filter (fun J => IsPoleGroup B C J ∧ ∀ i ∈ J, α i x = 0)).card

end GaleData

variable (F) in
open Classical in
/-- The graded pole-arrangement bound for a
weighted factorization of the left multiplication on the canonical totally singular three-space
with opposing ranks `b = 7`, `c ≥ 7`, and `b+c = r+3`. The two cleared primitive Gale vectors have degrees
`b-2-a_B` and `c-2-a_C`. At any finite set of distinct points their base orders `s_B,s_C` sum to at
least the number of pole lines through each point minus one, and the jet counts are bounded by
the quotient dimensions `(d²+d+2)/2`. -/
def ZornGradedPoleBound : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → Vec 3 F →ₗ[F] F), (∀ i, α i ≠ 0) →
    ∀ (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F),
    (∀ x : Vec 3 F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
      C.comp ((termDiagonal (fun i => α i x)).comp B)) →
    finrank F B.range = 7 → 7 ≤ finrank F C.range →
    finrank F B.range + finrank F C.range = Fintype.card ι + 3 →
    (∑ J ∈ formGroups α, galeLossB B J) + 2 ≤ finrank F B.range ∧
    (∑ J ∈ formGroups α, galeLossC C J) + 2 ≤ finrank F C.range ∧
    ∀ X : Finset (Vec 3 F), (∀ x ∈ X, x ≠ 0) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ s : F, x ≠ s • y) →
      ∃ sB sC : Vec 3 F → ℕ,
        (∀ x ∈ X, poleCountAt α B C x ≤ sB x + sC x + 1) ∧
        (∑ x ∈ X, (sB x + 1).choose 2) * 2 ≤
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) *
            (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) +
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) + 2 ∧
        (∑ x ∈ X, (sC x + 1).choose 2) * 2 ≤
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) *
            (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) +
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) + 2

section Combinatorics

theorem pole_charge_ge_mul (j k : ℕ) : j * k ≤ poleBaseLengthCharge (j + k) := by
  unfold poleBaseLengthCharge
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith [sq_nonneg ((j : ℤ) - k)]

theorem pole_charge_le_orders (m a b : ℕ) (hm : m ≤ 6) (hab : m ≤ a + b + 1) :
    poleBaseLengthCharge m ≤ Nat.choose (a+1) 2 + Nat.choose (b+1) 2 := by
  by_cases h2 : 2 ≤ m
  · exact pole_charge_minimum_from_two_orders m a b ⟨h2,hm⟩ (by omega)
  · have : poleBaseLengthCharge m = 0 := by
      unfold poleBaseLengthCharge; interval_cases m <;> rfl
    omega

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Pairs of lines, one from `R` and one outside `R`, are counted at their unique meeting point. -/
theorem pole_cross_pairs_counted (X : Finset β) (L R : Finset α) (T : β → Finset α)
    (hR : R ⊆ L) (hSub : ∀ x ∈ X, T x ⊆ L)
    (hUnique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x) :
    (∑ x ∈ X, (T x ∩ R).card * (T x \ R).card) = R.card * (L \ R).card := by
  let P (x : β) := (T x ∩ R) ×ˢ (T x \ R)
  have hUnion : X.biUnion P = R ×ˢ (L \ R) := by
    ext ⟨a,b⟩
    simp only [Finset.mem_biUnion,Finset.mem_product,Finset.mem_inter,Finset.mem_sdiff,P]
    constructor
    · rintro ⟨x,hx,⟨_,ha⟩,hb,hbR⟩
      exact ⟨ha,hSub x hx hb,hbR⟩
    · rintro ⟨ha,hbL,hbR⟩
      have hab : a ≠ b := fun h => hbR (h ▸ ha)
      obtain ⟨x,hx,hax,hbx⟩ := hMeet a (hR ha) b hbL hab
      exact ⟨x,hx,⟨hax,ha⟩,hbx,hbR⟩
  have hDis : (X : Set β).PairwiseDisjoint P := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h1 h2
    simp only [Finset.mem_product,Finset.mem_inter,Finset.mem_sdiff,P] at h1 h2
    have hab : a ≠ b := fun h => h1.2.2 (h ▸ h1.1.2)
    have hle := Finset.card_le_card (show ({a,b} : Finset α) ⊆ T x ∩ T y by
      intro c hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1,h2.1.1⟩
      · exact Finset.mem_inter.mpr ⟨h1.2.1,h2.2.1⟩)
    rw [Finset.card_pair hab] at hle
    have := hUnique x hx y hy hxy
    omega
  have h := Finset.card_biUnion hDis
  rw [hUnion,Finset.card_product] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.card_product _ _).symm

/-- A six-fold pole point costs nine, and every line outside it pays one unit for each of its
six crossings with the lines through that point. -/
theorem pole_charge_lower_with_sixfold (X : Finset β) (L : Finset α) (T : β → Finset α)
    (hSub : ∀ x ∈ X, T x ⊆ L)
    (hUnique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x)
    (q : β) (hq : q ∈ X) (h6 : (T q).card = 6) :
    9 + 6 * (L.card - 6) ≤ ∑ x ∈ X, poleBaseLengthCharge (T x).card := by
  have hCount := pole_cross_pairs_counted X L (T q) T (hSub q hq) hSub hUnique hMeet
  have hLR : (L \ T q).card = L.card - 6 := by
    rw [Finset.card_sdiff_of_subset (hSub q hq),h6]
  rw [h6,hLR] at hCount
  have hqTerm : (T q ∩ T q).card * (T q \ T q).card = 0 := by simp
  have hErase := Finset.sum_erase_add X (fun x => (T x ∩ T q).card * (T x \ T q).card) hq
  rw [hqTerm,add_zero,hCount] at hErase
  have hLe : (∑ x ∈ X.erase q, (T x ∩ T q).card * (T x \ T q).card) ≤
      ∑ x ∈ X.erase q, poleBaseLengthCharge (T x).card := by
    apply Finset.sum_le_sum
    intro x _
    have hc : (T x).card = (T x ∩ T q).card + (T x \ T q).card := by
      rw [add_comm,Finset.card_sdiff_add_card_inter]
    rw [hc]
    exact pole_charge_ge_mul _ _
  have hSplit := Finset.sum_erase_add X (fun x => poleBaseLengthCharge (T x).card) hq
  rw [h6] at hSplit
  change (∑ x ∈ X.erase q, poleBaseLengthCharge (T x).card) + 9 = _ at hSplit
  omega

/-- Pairs of lines inside `R` are counted at their unique meeting point. -/
theorem pole_inner_pairs_counted (X : Finset β) (L R : Finset α) (T : β → Finset α)
    (hR : R ⊆ L) (hSub : ∀ x ∈ X, T x ⊆ L)
    (hUnique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x) :
    (∑ x ∈ X, Nat.choose (T x ∩ R).card 2) = Nat.choose R.card 2 :=
  pole_line_pairs_counted_at_their_intersection X R (fun x => T x ∩ R)
    (fun _ _ => Finset.inter_subset_right)
    (fun x hx y hy hxy => (Finset.card_le_card (by
      intro a ha
      simp only [Finset.mem_inter] at ha ⊢
      exact ⟨ha.1.1,ha.2.1⟩)).trans (hUnique x hx y hy hxy))
    (fun a ha b hb hab => by
      obtain ⟨x,hx,h1,h2⟩ := hMeet a (hR ha) b (hR hb) hab
      exact ⟨x,hx,Finset.mem_inter.mpr ⟨h1,ha⟩,Finset.mem_inter.mpr ⟨h2,hb⟩⟩)

/-- Lower bound along a set `R` of lines through which at most two pass at a point, and when
two pass no other line does. -/
theorem pole_charge_lower_along_lines (X : Finset β) (L R : Finset α) (T : β → Finset α)
    (hR : R ⊆ L) (hSub : ∀ x ∈ X, T x ⊆ L)
    (hUnique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x)
    (hTwo : ∀ x ∈ X, (T x ∩ R).card ≤ 1 ∨ ((T x ∩ R).card = 2 ∧ (T x \ R).card = 0)) :
    R.card * (L \ R).card + Nat.choose R.card 2 ≤ ∑ x ∈ X, poleBaseLengthCharge (T x).card := by
  rw [← pole_cross_pairs_counted X L R T hR hSub hUnique hMeet,
    ← pole_inner_pairs_counted X L R T hR hSub hUnique hMeet,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hc : (T x).card = (T x ∩ R).card + (T x \ R).card := by
    rw [add_comm,Finset.card_sdiff_add_card_inter]
  rw [hc]
  rcases hTwo x hx with h | ⟨h2,h0⟩
  · have hch : Nat.choose (T x ∩ R).card 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch,add_zero]
    exact pole_charge_ge_mul _ _
  · rw [h2,h0]; decide

/-- If every point has at most four pole lines, at least two thirds of each pole pair is charged. -/
theorem pole_charge_two_thirds (X : Finset β) (L : Finset α) (T : β → Finset α)
    (hSub : ∀ x ∈ X, T x ⊆ L)
    (hUnique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (T x ∩ T y).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ x ∈ X, a ∈ T x ∧ b ∈ T x)
    (h5 : ∀ x ∈ X, (T x).card ≤ 5) :
    2 * Nat.choose L.card 2 ≤ 3 * (∑ x ∈ X, poleBaseLengthCharge (T x).card) +
      2 * (X.filter (fun x => (T x).card = 5)).card :=
  pole_base_length_lower_of_pair_count X (fun x => (T x).card) L.card h5
    (pole_line_pairs_counted_at_their_intersection X L T hSub hUnique hMeet)

end Combinatorics

end OctonionRank
