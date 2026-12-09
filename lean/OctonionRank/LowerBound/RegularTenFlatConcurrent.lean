import OctonionRank.LowerBound.RegularTenFlatSemilinear

/-! The concurrent case for dependent dyads, with the common vector of all nonsquare
polar planes placed at `e₀`. Every polar part then lies in the first row and column.
Its first-row vector `ℓ` and the diagonal `G` of the projected dyad satisfy
`G ∥ ℓ^[2]`. If the `ℓ` span at most two dimensions all nonsquare planes lie in a common
hyperplane. Otherwise `G` is a linear function of `ℓ`. A singular map gives a cross
pair, and an invertible one makes every label a fixed vector of a Frobenius-twisted map,
so at most seven directions occur. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The alternating matrix with prescribed first row and zero lower block. -/
def firstRowAlt (v : Fin 3 → F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, v 0, v 1, v 2; v 0, 0, 0, 0; v 1, 0, 0, 0; v 2, 0, 0, 0]

theorem firstRowAlt_isAlt (v : Fin 3 → F) : IsAltMatrix (firstRowAlt v) :=
  ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

/-- The first-row embedding as a linear map. -/
def firstRowAltLin : (Fin 3 → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun := firstRowAlt
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [firstRowAlt]
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [firstRowAlt]

theorem firstRowAltLin_injective : Function.Injective (firstRowAltLin (F := F)) := by
  intro v w h
  funext i
  have h' := congrFun (congrFun h 0) i.succ
  fin_cases i <;> simpa [firstRowAltLin, firstRowAlt] using h'

namespace RegularSide

variable (s : RegularSide F)

/-- First-row vector of the polar part. -/
def concLine (t : Fin 10) : Fin 3 → F := fun i => s.x t 0 * s.y t i.succ + s.x t i.succ * s.y t 0

/-- Diagonal of the projected dyad. -/
def concDiag (t : Fin 10) : Fin 3 → F := fun i => s.x t i.succ * s.y t i.succ

theorem conc_proj [CharP F 2] (hx : ∀ t, s.x t ≠ 0)
    (hconc : ∀ t, PairIndependent (s.x t) (s.y t) →
      (Pi.single 0 1 : Vec 4 F) ∈ Submodule.span F {s.x t, s.y t})
    (t : Fin 10) (i j : Fin 3) :
    s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ := by
  by_cases ht : PairIndependent (s.x t) (s.y t)
  · obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hconc t ht)
    have e0 := congrFun hαβ 0
    have ei := congrFun hαβ i.succ
    have ej := congrFun hαβ j.succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.succ_ne_zero, ite_false, ite_true] at e0 ei ej
    have h1 : α * (s.x t i.succ * s.y t j.succ - s.x t j.succ * s.y t i.succ) = 0 := by
      linear_combination s.y t j.succ * ei - s.y t i.succ * ej
    have h2 : β * (s.x t i.succ * s.y t j.succ - s.x t j.succ * s.y t i.succ) = 0 := by
      linear_combination -(s.x t j.succ) * ei + s.x t i.succ * ej
    apply sub_eq_zero.mp
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by rintro rfl; rw [hα] at e0; simp at e0
      exact (mul_eq_zero.mp h2).resolve_left hβ
    · exact (mul_eq_zero.mp h1).resolve_left hα
  · obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx t)
      ((not_pairIndependent_iff_polarPart (hx t)).mp ht)
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

variable {s} in
theorem conc_polar [CharP F 2]
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (t : Fin 10) : polarPart (s.dyad t) = firstRowAlt (s.concLine t) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have p01 := hproj t 0 1
  have p02 := hproj t 0 2
  have p12 := hproj t 1 2
  simp only [Fin.reduceSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at p01 p02 p12
  apply alt_ext (polarPart_dyadMatrix_isAlt _ _) (firstRowAlt_isAlt _) <;>
    simp [polarPart_dyadMatrix, firstRowAlt, concLine]
  · linear_combination p01 + (s.x t 2 * s.y t 1) * h2
  · linear_combination p02 + (s.x t 3 * s.y t 1) * h2
  · linear_combination p12 + (s.x t 3 * s.y t 2) * h2

variable {s} in
theorem conc_rel [CharP F 2]
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (t : Fin 10) (i j : Fin 3) :
    s.concDiag t i * s.concLine t j ^ 2 = s.concDiag t j * s.concLine t i ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [concDiag, concLine]
  have hp := hproj t i j
  linear_combination (s.x t 0 ^ 2 * s.y t i.succ * s.y t j.succ -
    s.y t 0 ^ 2 * s.x t i.succ * s.x t j.succ) * hp

theorem polarSpan_eq_firstRow (hpol : ∀ t, polarPart (s.dyad t) = firstRowAlt (s.concLine t)) :
    s.polarSpan = (Submodule.span F (Set.range s.concLine)).map firstRowAltLin := by
  rw [polarSpan, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext M
  simp only [Set.mem_range, Function.comp]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht, hpol]; rfl⟩, fun ⟨t, ht⟩ => ⟨t, by rw [← ht, hpol]; rfl⟩⟩

theorem finrank_polarSpan_firstRow
    (hpol : ∀ t, polarPart (s.dyad t) = firstRowAlt (s.concLine t)) :
    finrank F s.polarSpan = finrank F (Submodule.span F (Set.range s.concLine)) := by
  rw [s.polarSpan_eq_firstRow hpol]
  exact (Submodule.equivMapOfInjective _ firstRowAltLin_injective _).finrank_eq.symm

open Classical in
/-- Low-rank concurrent case: the nonsquare planes lie in a hyperplane. -/
theorem conc_low_false_of_card [CharP F 2] (hx : ∀ t, s.x t ≠ 0)
    (hSq : (Finset.univ.filter fun t => ¬ PairIndependent (s.x t) (s.y t)).card ≤ 3)
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (hlow : finrank F (Submodule.span F (Set.range s.concLine)) < 3) : False := by
  obtain ⟨ν, hν, hνz⟩ := exists_dot_orthogonal_vec _ hlow
  have hpol := conc_polar hproj
  let l : Vec 4 F := ![0, ν 0, ν 1, ν 2]
  have hl : l ≠ 0 := by
    intro h0
    apply hν
    funext i
    have := congrFun h0 i.succ
    fin_cases i <;> simpa [l] using this
  apply s.coplanar_false_of_card hx hSq hl
  intro t ht
  have hline : s.concLine t ≠ 0 := by
    intro h0
    apply polarPart_ne_zero_of_pairIndependent ht
    change polarPart (s.dyad t) = 0
    rw [hpol, h0]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨i, hi⟩ : ∃ i, s.concLine t i ≠ 0 := by
    by_contra! h0; exact hline (funext h0)
  have hdot := hνz (s.concLine t) (Submodule.subset_span ⟨t, rfl⟩)
  simp only [dot, Fin.sum_univ_three] at hdot
  have ex : s.concLine t i * dot l (s.x t) = s.x t i.succ * dot ν (s.concLine t) := by
    simp [dot, Fin.sum_univ_three, Fin.sum_univ_four, l, concLine]
    have h0 := hproj t i 0; have h1 := hproj t i 1; have h2' := hproj t i 2
    simp only [Fin.reduceSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2' ⊢
    linear_combination -(s.x t 0) * (ν 0 * h0 + ν 1 * h1 + ν 2 * h2')
  have ey : s.concLine t i * dot l (s.y t) = s.y t i.succ * dot ν (s.concLine t) := by
    simp [dot, Fin.sum_univ_three, Fin.sum_univ_four, l, concLine]
    have h0 := hproj t i 0; have h1 := hproj t i 1; have h2' := hproj t i 2
    simp only [Fin.reduceSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2' ⊢
    linear_combination (s.y t 0) * (ν 0 * h0 + ν 1 * h1 + ν 2 * h2')
  have hd : dot ν (s.concLine t) = 0 := by simp only [dot, Fin.sum_univ_three]; exact hdot
  rw [hd, mul_zero] at ex ey
  exact ⟨(mul_eq_zero.mp ex).resolve_left hi, (mul_eq_zero.mp ey).resolve_left hi⟩

/-- Low-rank concurrent case for dependent dyads. -/
theorem conc_low_false [CharP F 2] [IsAlgClosed F] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (hlow : finrank F (Submodule.span F (Set.range s.concLine)) < 3) : False := by
  classical
  exact s.conc_low_false_of_card hx (by convert s.square_card_le_three hrel hx hy) hproj hlow

end RegularSide

end OctonionRank
