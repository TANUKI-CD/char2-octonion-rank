import OctonionRank.LowerBound.EssentialLabels
import OctonionRank.Core
import Mathlib.Data.Matrix.Mul

/-! Abstract data of a regular ten-label flat after moving its annihilator to the
span of the two split idempotents. The ten nonlocal terms give two families of
projected dyads in the two off-diagonal four-by-four blocks. Their combinations along
the six-dimensional first coefficient space are the two blocks of Zorn multiplication,
which are alternating in characteristic two and are exchanged by Hodge duality. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The upper-right block of left multiplication by `(0,u,v,0)`, with `v = (u,v)` in
`Vec 6`, in the reindexed coordinates `(y₀,y₁,y₂,y₃)` and `(o₇,o₄,o₅,o₆)`. -/
def zornAltPlus (v : Vec 6 F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, v 3, v 4, v 5;
     v 3, 0, v 2, -v 1;
     v 4, -v 2, 0, v 0;
     v 5, v 1, -v 0, 0]

/-- The lower-left block, in the reindexed coordinates `(y₇,y₄,y₅,y₆)` and
`(o₀,o₁,o₂,o₃)`. It is the plus block with `u` and `v` exchanged. -/
def zornAltMinus (v : Vec 6 F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, v 0, v 1, v 2;
     v 0, 0, -v 5, v 4;
     v 1, v 5, 0, -v 3;
     v 2, -v 4, v 3, 0]

/-- The paired off-diagonal data of a regular ten-label flat. `α t` are the first
coefficients restricted to the six-space `X`, `x t ⊗ y t` the upper-right projected dyad,
and `x' t ⊗ y' t` the lower-left projected dyad. -/
structure RegularPairedData (F : Type*) [Field F] where
  α : Fin 10 → Vec 6 F
  x : Fin 10 → Vec 4 F
  y : Fin 10 → Vec 4 F
  x' : Fin 10 → Vec 4 F
  y' : Fin 10 → Vec 4 F
  plus : ∀ (v : Vec 6 F) (i j : Fin 4), ∑ t, dot (α t) v * x t i * y t j = zornAltPlus v i j
  minus : ∀ (v : Vec 6 F) (i j : Fin 4), ∑ t, dot (α t) v * x' t i * y' t j = zornAltMinus v i j
  six : ∀ S : Finset (Fin 10), S.card = 6 → ∀ v : Vec 6 F, (∀ t ∈ S, dot (α t) v = 0) → v = 0

/-- Local frames of the two diagonal blocks and the diagonal-block constraints:
off-diagonal frame coefficients of the nonlocal diagonal blocks cancel along `X`. -/
structure RegularDiagonalFrames (P : RegularPairedData F) where
  p₁ : Fin 4 → Vec 4 F
  q₁ : Fin 4 → Vec 4 F
  p₂ : Fin 4 → Vec 4 F
  q₂ : Fin 4 → Vec 4 F
  dual₁ : ∀ i j, i ≠ j → dot (p₁ i) (q₁ j) = 0
  dual₁_self : ∀ i, dot (p₁ i) (q₁ i) ≠ 0
  dual₂ : ∀ i j, i ≠ j → dot (p₂ i) (q₂ j) = 0
  dual₂_self : ∀ i, dot (p₂ i) (q₂ i) ≠ 0
  diag₁ : ∀ i j, i ≠ j → ∀ v : Vec 6 F,
    ∑ t, dot (P.α t) v * dot (P.x t) (p₁ i) * dot (P.y' t) (q₁ j) = 0
  diag₂ : ∀ i j, i ≠ j → ∀ v : Vec 6 F,
    ∑ t, dot (P.α t) v * dot (P.x' t) (p₂ i) * dot (P.y t) (q₂ j) = 0

end OctonionRank
