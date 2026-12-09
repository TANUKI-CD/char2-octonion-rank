import OctonionRank.LowerBound.FiveCircuitFinalSpaces

/-! The adjugate of the second compression inverts it up to `N(w) det m(w)`, and its Taylor
coefficients at the radical input lie in `Y₂`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

theorem fiveCircuit_dot_sub_right {n : ℕ} (a x x' : Vec n F) :
    dot a (x - x') = dot a x - dot a x' := by
  change dotLinear a (x - x') = _
  rw [map_sub]; rfl

theorem conjForm_def (f g w : Vec 8 F) : dot f (zorn (zornConjugate w) g) = conjForm f g w := rfl

theorem q_adjTri (q b p c w₁ w₂ w₃ t : Vec 8 F) :
    dot q (adjTri q b p c w₁ w₂ w₃ t) =
      minorDet q b p c w₁ w₂ * conjForm q t w₃ -
        (conjForm b c w₁ * conjForm q t w₂ - conjForm q c w₁ * conjForm b t w₂) * conjForm q p w₃ -
        (conjForm q p w₁ * conjForm b t w₂ - conjForm b p w₁ * conjForm q t w₂) * conjForm q c w₃ := by
  simp only [adjTri, fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, conjForm_def, minorDet]

theorem b_adjTri (q b p c w₁ w₂ w₃ t : Vec 8 F) :
    dot b (adjTri q b p c w₁ w₂ w₃ t) =
      minorDet q b p c w₁ w₂ * conjForm b t w₃ -
        (conjForm b c w₁ * conjForm q t w₂ - conjForm q c w₁ * conjForm b t w₂) * conjForm b p w₃ -
        (conjForm q p w₁ * conjForm b t w₂ - conjForm b p w₁ * conjForm q t w₂) * conjForm b c w₃ := by
  simp only [adjTri, fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, conjForm_def, minorDet]

theorem adjTri_diag_mem (q b p c w t : Vec 8 F) :
    dot q (adjTri q b p c w w w t) = 0 ∧ dot b (adjTri q b p c w w w t) = 0 := by
  rw [q_adjTri, b_adjTri, minorDet]
  constructor <;> ring

theorem adjLin_mem (q b p c x w t : Vec 8 F) :
    dot q (adjLin q b p c x w t) = 0 ∧ dot b (adjLin q b p c x w t) = 0 := by
  simp only [adjLin, fiveCircuit_dot_add_right, q_adjTri, b_adjTri, minorDet]
  constructor <;> ring

theorem adjQuad_mem (q b p c x w t : Vec 8 F) :
    dot q (adjQuad q b p c x w t) = 0 ∧ dot b (adjQuad q b p c x w t) = 0 := by
  simp only [adjQuad, fiveCircuit_dot_add_right, q_adjTri, b_adjTri, minorDet]
  constructor <;> ring

variable [CharP F 2] [IsAlgClosed F]

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

theorem mem_Y2 (ff : FiveFinal sp x i j k) (t : Vec 8 F) :
    t ∈ ff.Y2 ↔ dot (d.b e₁) t = 0 ∧ dot (d.b j) t = 0 := Iff.rfl

/-- `P₂ L_w Adj(w) = N(w) det m(w)` on `Z₂`. -/
theorem slice_adj2 (ff : FiveFinal sp x i j k) (w t : Vec 8 F) (ht : t ∈ ff.Z2) :
    ff.proj2 (zorn w (ff.adj2 w t)) = (zornNorm w * ff.det2 w) • t := by
  have hL : zorn w (ff.adj2 w t) = ff.det2 w • (zornNorm w • t) -
      (conjForm (d.b j) (d.c k) w * conjForm (d.b e₁) t w -
        conjForm (d.b e₁) (d.c k) w * conjForm (d.b j) t w) • (zornNorm w • d.c e₂) -
      (conjForm (d.b e₁) (d.c e₂) w * conjForm (d.b j) t w -
        conjForm (d.b j) (d.c e₂) w * conjForm (d.b e₁) t w) • (zornNorm w • d.c k) := by
    change zornLeft w (adjTri _ _ _ _ w w w t) = _
    simp only [adjTri, map_sub, map_smul]
    change _ • zorn w (zorn (zornConjugate w) t) - _ • zorn w (zorn (zornConjugate w) (d.c e₂)) -
      _ • zorn w (zorn (zornConjugate w) (d.c k)) = _
    rw [zorn_left_conjugate, zorn_left_conjugate, zorn_left_conjugate]
    rfl
  rw [hL, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    ff.proj2_of_mem ht, ff.proj2_p, ff.proj2_ck]
  simp only [smul_zero, sub_zero]
  rw [smul_smul, mul_comm]

/-- `Adj(w) P₂ L_w = N(w) det m(w)` on `Y₂`. -/
theorem adj_slice2 (ff : FiveFinal sp x i j k) (w y' : Vec 8 F) (hy : y' ∈ ff.Y2) :
    ff.adj2 w (ff.proj2 (zorn w y')) = (zornNorm w * ff.det2 w) • y' := by
  obtain ⟨hq, hb⟩ := (ff.mem_Y2 y').mp hy
  set g := zorn w y'
  set a := dot g z
  set bb := (ff.phiL (d.c k))⁻¹ * ff.phiL g
  have hP : ff.proj2 g = g - a • d.c e₂ - bb • d.c k := ff.proj2_apply g
  have hLt : zorn (zornConjugate w) (ff.proj2 g) = zornNorm w • y' -
      a • zorn (zornConjugate w) (d.c e₂) - bb • zorn (zornConjugate w) (d.c k) := by
    rw [hP]
    change zornLeft (zornConjugate w) _ = _
    rw [map_sub, map_sub, map_smul, map_smul]
    change zorn (zornConjugate w) g - a • zorn (zornConjugate w) (d.c e₂) -
      bb • zorn (zornConjugate w) (d.c k) = _
    rw [show zorn (zornConjugate w) g = zornNorm w • y' from zorn_conjugate_left w y']
  have hq' : conjForm (d.b e₁) (ff.proj2 g) w =
      -(a * conjForm (d.b e₁) (d.c e₂) w) - bb * conjForm (d.b e₁) (d.c k) w := by
    rw [← conjForm_def, hLt, fiveCircuit_dot_sub_right, fiveCircuit_dot_sub_right,
      fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, hq,
      conjForm_def, conjForm_def]
    ring
  have hb' : conjForm (d.b j) (ff.proj2 g) w =
      -(a * conjForm (d.b j) (d.c e₂) w) - bb * conjForm (d.b j) (d.c k) w := by
    rw [← conjForm_def, hLt, fiveCircuit_dot_sub_right, fiveCircuit_dot_sub_right,
      fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, hb,
      conjForm_def, conjForm_def]
    ring
  unfold adj2 adjTri det2 minorDet
  rw [hq', hb', hLt]
  funext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end FiveFinal

end OctonionRank
