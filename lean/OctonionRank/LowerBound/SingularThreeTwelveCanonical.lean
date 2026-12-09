import OctonionRank.LowerBound.SingularThreeTwelveRadicals
import OctonionRank.LowerBound.SingularSixCircuitTransport

/-! Coordinate facts for the canonical totally singular three-space `⟨e₀,e₁,e₂⟩`, and the
exclusion of an eleven-label restriction whose seven other labels have second factors of rank at
most five. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

theorem stt_dot_single_right (v : Vec 8 F) (k : Fin 8) : dot v (Pi.single k 1) = v k := by
  simp [dot, Pi.single_apply]

theorem stt_dot_single_left (v : Vec 8 F) (k : Fin 8) : dot (Pi.single k 1) v = v k := by
  simp [dot, Pi.single_apply]

theorem stt_zorn_apply_seven (x y : Vec 8 F) :
    zorn x y 7 = x 4 * y 1 + x 5 * y 2 + x 6 * y 3 + x 7 * y 7 := rfl

theorem stt_zorn_right_e6 (x : Vec 8 F) :
    zorn x (Pi.single 6 1) = ![x 3, -x 5, x 4, 0, 0, 0, x 7, 0] := by
  funext j
  fin_cases j <;> simp [zorn]

/-- The second input `e₆` annihilates the canonical three-space. -/
theorem stt_zorn_canonical_mul_e6 (x : Vec 8 F) (hx : x ∈ (canonicalSingularThreeSpace : Submodule F _)) :
    zorn x (Pi.single 6 1) = 0 := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx
  rw [stt_zorn_right_e6, h3, h4, h5, h7]
  funext j
  fin_cases j <;> simp

/-- Products with the canonical three-space have zero last coordinate. -/
theorem stt_zorn_canonical_seven (x y : Vec 8 F) (hx : x ∈ (canonicalSingularThreeSpace : Submodule F _)) :
    dot (Pi.single 7 1) (zorn x y) = 0 := by
  obtain ⟨_, h4, h5, h6, h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx
  rw [stt_dot_single_left, stt_zorn_apply_seven, h4, h5, h6, h7]
  ring

/-- An explicit first-input radical of a three-space in the coordinate block `(y₀,y₄,y₅,y₆)`. -/
theorem stt_zorn_block_radical (a0 a1 a2 : F) (y : Vec 8 F) (h1 : y 1 = 0) (h2 : y 2 = 0)
    (h3 : y 3 = 0) (h7 : y 7 = 0) (h6 : y 6 = -(a0 * y 0 + a1 * y 4 + a2 * y 5)) :
    zorn ![a0, a1, a2, 1, 0, 0, 0, 0] y = 0 := by
  funext j
  fin_cases j <;> simp [zorn, h1, h2, h3, h7, h6]

theorem stt_zorn_radical_e7 (a0 a1 a2 : F) (ζ : Vec 8 F) :
    dot (zorn ![a0, a1, a2, 1, 0, 0, 0, 0] (Pi.single 7 1)) ζ = a1 * ζ 1 + a2 * ζ 2 + ζ 3 := by
  simp [zorn, dot, Fin.sum_univ_succ]
  ring

theorem stt_zorn_radical_e2 (a0 a1 a2 : F) (ζ : Vec 8 F) :
    dot (zorn ![a0, a1, a2, 1, 0, 0, 0, 0] (Pi.single 2 1)) ζ = a0 * ζ 2 - ζ 4 + a1 * ζ 6 := by
  simp [zorn, dot, Fin.sum_univ_succ]
  ring

theorem stt_zorn_radical_e1 (a0 a1 a2 : F) (ζ : Vec 8 F) :
    dot (zorn ![a0, a1, a2, 1, 0, 0, 0, 0] (Pi.single 1 1)) ζ = a0 * ζ 1 + ζ 5 - a2 * ζ 6 := by
  simp [zorn, dot, Fin.sum_univ_succ]
  ring

theorem stt_zorn_e7_e7 : zorn (Pi.single 7 1 : Vec 8 F) (Pi.single 7 1) 7 = 1 := by
  simp [zorn]

theorem stt_zorn_e3_e6 : zorn (Pi.single 3 1 : Vec 8 F) (Pi.single 6 1) 0 = 1 := by
  simp [zorn]

end OctonionRank
