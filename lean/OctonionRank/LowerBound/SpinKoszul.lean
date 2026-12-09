import OctonionRank.LowerBound.SpinFrame

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The input and output of the conic Koszul map, listed in the orders
constant, linear, and quadratic and then in the two spin coordinates. -/
abbrev SpinKoszulCoordinates (F : Type*) := Vec 4 F × Vec 4 F × Vec 4 F × Vec 4 F × Vec 4 F × Vec 4 F

variable [CharP F 2]

def spinKoszulEquiv : SpinKoszulCoordinates F ≃ₗ[F] SpinKoszulCoordinates F where
  toFun w := (w.2.2.1 + w.2.2.2.2.2, w.2.2.2.2.1, w.1, w.2.2.2.2.2,
    w.2.1, w.1 + w.2.2.2.1)
  invFun w := (w.2.2.1,w.2.2.2.2.1,w.1 + w.2.2.2.1,w.2.2.2.2.2 + w.2.2.1,
    w.2.1,w.2.2.2.1)
  left_inv := by
    rintro ⟨a,b,c,d,e,f⟩
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h (v : Vec 4 F) : v + v = 0 := by rw [← two_smul F v,hTwo,zero_smul]
    change (a,b,(c+f)+f,(a+d)+a,e,f) = _
    rw [add_assoc,h f,add_zero,add_comm a d,add_assoc,h a,add_zero]
  right_inv := by
    rintro ⟨a,b,c,d,e,f⟩
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h (v : Vec 4 F) : v + v = 0 := by rw [← two_smul F v,hTwo,zero_smul]
    change ((a+d)+d,b,c,d,e,c+(f+c)) = _
    rw [add_assoc,h d,add_zero,add_comm f c,← add_assoc,h c,zero_add]
  map_add' := by
    rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩
    change ((c+i)+(f+l), e+k, a+g, f+l,b+h,(a+g)+(d+j)) =
      ((c+f)+(i+l),e+k,a+g,f+l,b+h,(a+d)+(g+j))
    rw [add_add_add_comm c i f l,add_add_add_comm a g d j]
  map_smul' := by
    rintro s ⟨a,b,c,d,e,f⟩
    change (s • c + s • f,s • e,s • a,s • f,s • b,s • a + s • d) =
       (s • (c+f), s • e, s • a, s • f,s • b,s • (a+d))
    rw [smul_add,smul_add]

def spinKoszulVeronese (s t : F) (u v : Vec 4 F) : SpinKoszulCoordinates F :=
  (s ^ 2 • u, s ^ 2 • v,(s*t) • u,(s*t) • v,t ^ 2 • u,t ^ 2 • v)

def spinKoszulPair (s t : F) (b₀ b₁ : Dual F (Vec 4 F)) (w : SpinKoszulCoordinates F) : F :=
  s ^ 2 * (b₀ w.1 + b₁ w.2.1) +
    (s*t) * (b₀ w.2.2.1 + b₁ w.2.2.2.1) +
    t ^ 2 * (b₀ w.2.2.2.2.1 + b₁ w.2.2.2.2.2)

theorem spin_koszul_inverse_pairing
    (r₀ r₁ s₀ s₁ : F) (b₀ b₁ : Dual F (Vec 4 F)) (c₀ c₁ : Vec 4 F) :
    spinKoszulPair r₀ r₁ b₀ b₁ ((spinKoszulEquiv (F := F)).symm (spinKoszulVeronese s₀ s₁ c₀ c₁)) =
      (r₀*s₁ + r₁*s₀) *
        (s₀ * (r₀ * b₀ c₀ + r₁ * b₀ c₁) + s₁ * (r₀ * b₁ c₀ + r₁ * b₁ c₁)) := by
  change r₀ ^ 2 * (b₀ ((s₀*s₁) • c₀) + b₁ (s₁ ^ 2 • c₀)) +
    (r₀*r₁) * (b₀ (s₀ ^ 2 • c₀ + (s₀*s₁) • c₁) +
      b₁ (s₁ ^ 2 • c₁ + (s₀*s₁) • c₀)) +
    r₁ ^ 2 * (b₀ (s₀ ^ 2 • c₁) + b₁ ((s₀*s₁) • c₁)) = _
  simp only [map_add,map_smul,smul_eq_mul]
  ring

end OctonionRank
