import OctonionRank.LowerBound.SingularSixCircuitCanonical

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Two vectors of `F³` with a nonzero `2×2` minor. -/
def MinorIndependent (x y : Fin 3 → F) : Prop :=
  x 0 * y 1 - x 1 * y 0 ≠ 0 ∨ x 0 * y 2 - x 2 * y 0 ≠ 0 ∨ x 1 * y 2 - x 2 * y 1 ≠ 0

/-- A vector parallel to two minor-independent vectors is zero. -/
theorem eq_zero_of_parallel_two {x y v : Fin 3 → F} (hxy : MinorIndependent x y)
    (hx0 : x 0 * v 1 = x 1 * v 0) (hx1 : x 0 * v 2 = x 2 * v 0) (hx2 : x 1 * v 2 = x 2 * v 1)
    (hy0 : y 0 * v 1 = y 1 * v 0) (hy1 : y 0 * v 2 = y 2 * v 0) (hy2 : y 1 * v 2 = y 2 * v 1) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  have key (M : F) (hM : M ≠ 0) (h0 : M * v 0 = 0) (h1 : M * v 1 = 0) (h2 : M * v 2 = 0) :
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
    ⟨(mul_eq_zero.mp h0).resolve_left hM,(mul_eq_zero.mp h1).resolve_left hM,
      (mul_eq_zero.mp h2).resolve_left hM⟩
  rcases hxy with h | h | h
  · exact key _ h (by linear_combination -x 0 * hy0 + y 0 * hx0)
      (by linear_combination y 1 * hx0 - x 1 * hy0)
      (by linear_combination x 0 * hy2 + y 2 * hx0 - x 1 * hy1)
  · exact key _ h (by linear_combination -x 0 * hy1 + y 0 * hx1)
      (by linear_combination -x 0 * hy2 + y 1 * hx1 - x 2 * hy0)
      (by linear_combination y 2 * hx1 - x 2 * hy1)
  · exact key _ h (by linear_combination -x 1 * hy1 + y 0 * hx2 + x 2 * hy0)
      (by linear_combination -x 1 * hy2 + y 1 * hx2)
      (by linear_combination y 2 * hx2 - x 2 * hy2)

theorem minorIndependent_ne_zero {x y : Fin 3 → F} (h : MinorIndependent x y) : x ≠ 0 := by
  rintro rfl
  rcases h with h | h | h <;> simp at h

/-- A second input killed by two independent points of the canonical three-space lies in the
scalar-pairing four-space. -/
theorem zorn_pencil_right_kernel_coordinates {x₁ x₂ : Fin 3 → F} (hx : MinorIndependent x₁ x₂)
    (y : Vec 8 F)
    (h₁ : zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁) y = 0)
    (h₂ : zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂) y = 0) :
    y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 7 = 0 := by
  rw [canonicalSingularThree_mulVec] at h₁ h₂
  have e (x : Fin 3 → F) (h : zorn ![x 0,x 1,x 2,0,0,0,0,0] y = 0) :
      x 0 * y 3 = 0 ∧ x 2 * y 3 = 0 ∧ x 1 * y 3 = 0 ∧
      x 0 * y 1 = x 1 * (-y 7) ∧ x 0 * y 2 = x 2 * (-y 7) ∧ x 1 * y 2 = x 2 * y 1 := by
    have c1 := congrFun h 1
    have c2 := congrFun h 2
    have c3 := congrFun h 3
    have c4 := congrFun h 4
    have c5 := congrFun h 5
    have c6 := congrFun h 6
    simp [zorn] at c1 c2 c3 c4 c5 c6
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rcases c3 with h | h <;> simp [h]
    · rcases c4 with h | h <;> simp [h]
    · rcases c5 with h | h <;> simp [h]
    · linear_combination c1
    · linear_combination c2
    · linear_combination c6
  obtain ⟨a3,_,b3,a1,a2,a6⟩ := e x₁ h₁
  obtain ⟨_,_,_,d1,d2,d6⟩ := e x₂ h₂
  have hx0 := minorIndependent_ne_zero hx
  have hy3 : y 3 = 0 := by
    by_contra hy
    apply hx0
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp a3).resolve_right hy
    · exact (mul_eq_zero.mp b3).resolve_right hy
    · exact (mul_eq_zero.mp (by assumption : x₁ 2 * y 3 = 0)).resolve_right hy
  obtain ⟨v0,v1,v2⟩ := eq_zero_of_parallel_two (v := ![-y 7,y 1,y 2]) hx
    (by simpa using a1) (by simpa using a2) (by simpa using a6)
    (by simpa using d1) (by simpa using d2) (by simpa using d6)
  simp at v0 v1 v2
  exact ⟨v1,v2,hy3,v0⟩

/-- An output covector annihilating all products with two independent points of the canonical
three-space lies in the four-space of the coordinates `3,4,5,7`. -/
theorem zorn_pencil_output_kernel_coordinates {x₁ x₂ : Fin 3 → F} (hx : MinorIndependent x₁ x₂)
    (z : Vec 8 F)
    (h₁ : ∀ y, dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁) y) z = 0)
    (h₂ : ∀ y, dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂) y) z = 0) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 6 = 0 := by
  have e (x : Fin 3 → F)
      (h : ∀ y, dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) y) z = 0) :
      x 0 * z 0 = 0 ∧ x 1 * z 0 = 0 ∧ x 2 * z 0 = 0 ∧
      x 0 * (-z 2) = x 1 * z 6 ∧ x 0 * z 1 = x 2 * z 6 ∧ x 1 * z 1 = x 2 * (-z 2) := by
    have f (j : Fin 8) := h (Pi.single j 1)
    simp only [canonicalSingularThree_mulVec] at f
    have e0 := f 0
    have e4 := f 4
    have e5 := f 5
    have e1 := f 1
    have e2 := f 2
    have e7 := f 7
    simp [dot,zorn,Fin.sum_univ_succ,Pi.single_apply] at e0 e4 e5 e1 e2 e7
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · first | (rcases e0 with h | h <;> simp [h]) | linear_combination e0
    · first | (rcases e4 with h | h <;> simp [h]) | linear_combination e4
    · first | (rcases e5 with h | h <;> simp [h]) | linear_combination e5
    · linear_combination -e2
    · linear_combination e1
    · linear_combination e7
  obtain ⟨a0,a4,a5,a1,a2,a6⟩ := e x₁ h₁
  obtain ⟨_,_,_,d1,d2,d6⟩ := e x₂ h₂
  have hx0 := minorIndependent_ne_zero hx
  have hz0 : z 0 = 0 := by
    by_contra hz
    apply hx0
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp a0).resolve_right hz
    · exact (mul_eq_zero.mp a4).resolve_right hz
    · exact (mul_eq_zero.mp a5).resolve_right hz
  obtain ⟨v0,v1,v2⟩ := eq_zero_of_parallel_two (v := ![z 6,-z 2,z 1]) hx
    (by simpa using a1) (by simpa using a2) (by simpa using a6)
    (by simpa using d1) (by simpa using d2) (by simpa using d6)
  simp at v0 v1 v2
  exact ⟨hz0,v2,v1,v0⟩

end OctonionRank
