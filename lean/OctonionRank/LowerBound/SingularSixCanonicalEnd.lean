import OctonionRank.LowerBound.ThreeModeNullActivity

namespace OctonionRank

variable {F : Type*} [Field F]

theorem zorn_singular_three_complementary_kernels_force_zero
    (x : Vec 8 F)
    (hSecond : ∀ c t₁ t₂ : F, ∃ t₃ : F, zorn x (![c,0,0,0,t₁,t₂,t₃,0] : Vec 8 F) = 0)
    (z : Vec 8 F) (hz₁ : z 1 = 0) (hz₂ : z 2 = 0) (hz₃ : z 3 ≠ 0)
    (hThird : ∀ y : Vec 8 F, dot (zorn x y) z = 0) :
    x = 0 := by
  obtain ⟨a,ha⟩ := hSecond 1 0 0
  obtain ⟨b,hb⟩ := hSecond 0 1 0
  obtain ⟨c,hc⟩ := hSecond 0 0 1
  have hx₄ : x 4 = 0 := by simpa [zorn] using congrFun ha (4 : Fin 8)
  have hx₅ : x 5 = 0 := by simpa [zorn] using congrFun ha (5 : Fin 8)
  have hx₆ : x 6 = 0 := by simpa [zorn,hx₄] using congrFun hb (2 : Fin 8)
  have hx₇ : x 7 = 0 := by simpa [zorn] using congrFun hb (4 : Fin 8)
  have hx₃ : x 3 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hz₃
    have h := hThird ![0,0,0,0,0,0,0,1]
    simpa [dot,zorn,hz₁,hz₂,hx₇,Fin.sum_univ_succ] using h
  have hx₀ : x 0 = 0 := by simpa [zorn,hx₃] using congrFun ha (0 : Fin 8)
  have hx₁ : x 1 = 0 := by simpa [zorn,hx₃] using congrFun hb (0 : Fin 8)
  have hx₂ : x 2 = 0 := by simpa [zorn,hx₃] using congrFun hc (0 : Fin 8)
  funext i
  fin_cases i <;> assumption

end OctonionRank
