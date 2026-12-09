# Abstract data of the common-factor branch (`CuspCore`)

Module: `CuspQuarticCore` (with `CuspQuarticCross` for the cross product `cross3`).
Hypotheses: `[Field F]`. Theorems that use the data add `[CharP F 2]`, and `[IsAlgClosed F]` where square roots are taken.

`CuspCore F` packages, at the level of the ten labels, what the decomposition gives in the
branch where both off-diagonal polar images have common wedge factors. The bridge
(`CuspQuarticBridge*`) builds it from `RegularPairedData`.

## Fields

* `r t ∈ F⁴` are the square-root columns. `four`: a covector killing four distinct `r t` is zero, i.e. every four columns are independent.
* Plus side:
  * diagonal roots `xA, xB, x3`;
  * polar roots `lA, lB, l3`.
* Minus side:
  * diagonal roots `xA, xB, y3`. The first two coincide with the plus side's; this is Claim A, the shared plane `P`.
  * polar roots `mA, mB, m3`.
* `τ t` is a finite parameter of each label, with
  * `par1`: `xB·r = τ² xA·r`,
  * `par2`: `lB·r = τ lA·r`,
  * `par3`: `mB·r = τ mA·r`.

  These are the split conditions `g ∥ ℓ^[2]` restricted to the shared plane, solved for a common parameter. All signs are irrelevant in characteristic two.
* `splitP`, `splitM` are the remaining split minors between `A` and the third coordinate.
* `hodge` is the Hodge quadric `(α xA + β xB)·y3 + x3·(α' xA + β' xB) + c0² = 0` at every label, with `hodge_ne : (α',β') ≠ 0`. Here `α xA + β xB = γ₋(a₊)` and `α' xA + β' xB = γ₊(a₋)`.
* `conicP`, `conicM`: no nonzero quadratic form vanishes on all ten triples `(xA,xB,x3)(r t)`, resp. `(xA,xB,y3)(r t)`. This is the full projected symmetric span.
* `indepM : (xA,xB,x3,y3)` independent. This says the two diagonal-root spaces differ.
* `indepL`, `indepL'`: the polar roots are independent on each side.

## Derived objects

`CuspCore.c1/c2/c3 τ` are the three parameter covectors. `CuspCore.Coincident` says they are dependent for every `τ`; this is the "coincident scroll" case. `CuspCore.rho` (module `CuspQuarticCurve`) is the polynomial curve `cross3 P1 P2 P3`.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf) · [Written proof](../../proofs/common_factor_quartic_intersection.pdf)
