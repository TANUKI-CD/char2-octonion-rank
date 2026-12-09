import OctonionRank.LowerBound.RegularTenFlatMeeting

/-! The coplanar case for dependent dyads: if every nonsquare label has both factors
in a fixed hyperplane, a cross-pair functional kills every dyad. Square labels number
at most three, since four of them would force all labels to be squares. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem not_pairIndependent_iff_polarPart [CharP F 2] {u v : Vec 4 F} (hu : u ≠ 0) :
    ¬ PairIndependent u v ↔ RegularSide.polarPart (dyadMatrix u v) = 0 := by
  constructor
  · intro h
    by_contra hp
    apply h
    apply pairIndependent_of_not_proportional hu
    rintro c rfl
    apply hp
    ext i j
    rw [polarPart_dyadMatrix]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination (c * u i * u j) * h2
  · intro h hp
    exact polarPart_ne_zero_of_pairIndependent hp h

theorem exists_pairIndependent_right {l : Vec 4 F} (hl : l ≠ 0) :
    ∃ m : Vec 4 F, PairIndependent l m := by
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! h0; exact hl (funext h0)
  have hEx : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i := by decide
  obtain ⟨j, hj⟩ := hEx i
  exact ⟨Pi.single j 1, i, j, by simp [Pi.single_apply, hj, Ne.symm hj, hi]⟩

namespace RegularSide

variable (s : RegularSide F)

open Classical in
/-- At most three labels are squares when the dyads are dependent. -/
theorem square_card_le_three [CharP F 2] [IsAlgClosed F] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) :
    (Finset.univ.filter fun t => ¬ PairIndependent (s.x t) (s.y t)).card ≤ 3 := by
  classical
  by_contra hc
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (Finset.univ.filter
    fun t => ¬ PairIndependent (s.x t) (s.y t)).card by omega)
  apply s.not_all_square hrel hx hy
  apply s.all_square_of_four S hSc
  intro t ht
  exact (not_pairIndependent_iff_polarPart (hx t)).mp (Finset.mem_filter.mp (hS ht)).2

open Classical in
/-- Coplanar nonsquare planes are impossible when at most three labels are squares. -/
theorem coplanar_false_of_card [CharP F 2] (hx : ∀ t, s.x t ≠ 0)
    (hSq : (Finset.univ.filter fun t => ¬ PairIndependent (s.x t) (s.y t)).card ≤ 3)
    {l : Vec 4 F} (hl : l ≠ 0)
    (hplane : ∀ t, PairIndependent (s.x t) (s.y t) → dot l (s.x t) = 0 ∧ dot l (s.y t) = 0) :
    False := by
  let Sq := Finset.univ.filter fun t => ¬ PairIndependent (s.x t) (s.y t)
  have hSq' : Sq.card ≤ 3 := hSq
  let S : Submodule F (Vec 4 F) := Submodule.span F ↑(Sq.image s.x)
  have hS : finrank F S < 4 := by
    have h1 : finrank F S ≤ (Sq.image s.x).card := finrank_span_finset_le_card (R := F) _
    have h2 := (Finset.card_image_le (s := Sq) (f := s.x))
    omega
  obtain ⟨μ, hμ, hμS⟩ := exists_dot_orthogonal S hS
  have hsq (t : Fin 10) (ht : ¬ PairIndependent (s.x t) (s.y t)) :
      dot μ (s.x t) = 0 ∧ dot μ (s.y t) = 0 := by
    have h1 : dot μ (s.x t) = 0 := hμS _ (Submodule.subset_span (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩))
    refine ⟨h1, ?_⟩
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx t)
      ((not_pairIndependent_iff_polarPart (hx t)).mp ht)
    rw [hc]
    simp only [dot, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [show (∑ i, μ i * (c * s.x t i)) = c * ∑ i, μ i * s.x t i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h1, mul_zero]
  by_cases hlm : PairIndependent l μ
  · apply s.cross_pair_false hlm
    intro t
    by_cases ht : PairIndependent (s.x t) (s.y t)
    · rw [(hplane t ht).1, zero_mul]
    · rw [(hsq t ht).2, mul_zero]
  · obtain ⟨c, hc⟩ : ∃ c : F, μ = c • l := by
      by_contra! h
      exact hlm (pairIndependent_of_not_proportional hl h)
    have hc0 : c ≠ 0 := by rintro rfl; exact hμ (by rw [hc, zero_smul])
    have hall (t : Fin 10) : dot l (s.x t) = 0 := by
      by_cases ht : PairIndependent (s.x t) (s.y t)
      · exact (hplane t ht).1
      · have := (hsq t ht).1
        rw [hc] at this
        simp only [dot, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [show (∑ i, c * l i * s.x t i) = c * ∑ i, l i * s.x t i by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring] at this
        exact (mul_eq_zero.mp this).resolve_left hc0
    obtain ⟨m, hm⟩ := exists_pairIndependent_right hl
    apply s.cross_pair_false hm
    intro t
    rw [hall t, zero_mul]

/-- Coplanar nonsquare planes are impossible for dependent dyads. -/
theorem coplanar_false [CharP F 2] [IsAlgClosed F] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) {l : Vec 4 F} (hl : l ≠ 0)
    (hplane : ∀ t, PairIndependent (s.x t) (s.y t) → dot l (s.x t) = 0 ∧ dot l (s.y t) = 0) :
    False := by
  classical
  exact s.coplanar_false_of_card hx (by convert s.square_card_le_three hrel hx hy) hl hplane

end RegularSide

end OctonionRank
