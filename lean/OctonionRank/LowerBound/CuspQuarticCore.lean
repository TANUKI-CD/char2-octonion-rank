import OctonionRank.LowerBound.CuspQuarticCross
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Abstract label data of the common-factor branch, after the normalizations of the bridge
(`CuspQuarticBridge`).  Ten vectors `rₜ ∈ F⁴` (the square-root columns), every four independent.
On the plus side the diagonal roots are the covectors `(xA, xB, x3)` and the polar roots
`(lA, lB, l3)`; on the minus side the diagonal roots are `(xA, xB, y3)` (the first two are shared,
this is the Hodge incidence of the two common factors) and the polar roots `(mA, mB, m3)`.
Every label has a finite parameter `τ` with `xB = τ² xA`, `lB = τ lA`, `mB = τ mA` at `rₜ`
(the split conditions restricted to the shared plane).  The remaining split minors, the Hodge
quadric, and the full-span (no conic) conditions on both sides are recorded as well. -/

namespace OctonionRank

variable (F : Type*) [Field F]

/-- Abstract normalized data of the common-factor branch. -/
structure CuspCore where
  r : Fin 10 → Vec 4 F
  four : ∀ (c : Vec 4 F) (S : Finset (Fin 10)), S.card = 4 → (∀ t ∈ S, dot c (r t) = 0) → c = 0
  xA : Vec 4 F
  xB : Vec 4 F
  x3 : Vec 4 F
  y3 : Vec 4 F
  lA : Vec 4 F
  lB : Vec 4 F
  l3 : Vec 4 F
  mA : Vec 4 F
  mB : Vec 4 F
  m3 : Vec 4 F
  c0 : Vec 4 F
  α : F
  β : F
  α' : F
  β' : F
  τ : Fin 10 → F
  par1 : ∀ t, dot xB (r t) + τ t ^ 2 * dot xA (r t) = 0
  par2 : ∀ t, dot lB (r t) + τ t * dot lA (r t) = 0
  par3 : ∀ t, dot mB (r t) + τ t * dot mA (r t) = 0
  splitP : ∀ t, dot xA (r t) * dot l3 (r t) ^ 2 = dot x3 (r t) * dot lA (r t) ^ 2
  splitM : ∀ t, dot xA (r t) * dot m3 (r t) ^ 2 = dot y3 (r t) * dot mA (r t) ^ 2
  hodge : ∀ t, (α * dot xA (r t) + β * dot xB (r t)) * dot y3 (r t) +
    dot x3 (r t) * (α' * dot xA (r t) + β' * dot xB (r t)) + dot c0 (r t) ^ 2 = 0
  hodge_ne : α' ≠ 0 ∨ β' ≠ 0
  conicP : ∀ a b c d e f : F, (∀ t, a * dot xA (r t) ^ 2 + b * dot xB (r t) ^ 2 +
      c * dot x3 (r t) ^ 2 + d * (dot xA (r t) * dot xB (r t)) +
      e * (dot xA (r t) * dot x3 (r t)) + f * (dot xB (r t) * dot x3 (r t)) = 0) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0
  conicM : ∀ a b c d e f : F, (∀ t, a * dot xA (r t) ^ 2 + b * dot xB (r t) ^ 2 +
      c * dot y3 (r t) ^ 2 + d * (dot xA (r t) * dot xB (r t)) +
      e * (dot xA (r t) * dot y3 (r t)) + f * (dot xB (r t) * dot y3 (r t)) = 0) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0
  indepM : LinearIndependent F ![xA, xB, x3, y3]
  indepL : LinearIndependent F ![lA, lB, l3]
  indepL' : LinearIndependent F ![mA, mB, m3]

variable {F}

namespace CuspCore

/-- The three parameter covectors at `τ`. -/
def c1 (D : CuspCore F) (τ : F) : Vec 4 F := fun i => D.xB i + τ ^ 2 * D.xA i
def c2 (D : CuspCore F) (τ : F) : Vec 4 F := fun i => D.lB i + τ * D.lA i
def c3 (D : CuspCore F) (τ : F) : Vec 4 F := fun i => D.mB i + τ * D.mA i

/-- The coincident-scroll case: the three parameter covectors are dependent at every `τ`. -/
def Coincident (D : CuspCore F) : Prop := ∀ τ : F, cross3 (D.c1 τ) (D.c2 τ) (D.c3 τ) = 0

end CuspCore

end OctonionRank
