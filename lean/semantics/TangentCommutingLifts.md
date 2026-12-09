# Commuting lifts at a tangent pair

[Lean source](../OctonionRank/LowerBound/TangentCommutingLifts.lean)

This is abstract linear algebra, the commuting-diagonal step of [QuaternionRestriction.md](QuaternionRestriction.md) in a form with an error term.

## Setup

A decomposition restricted to some labels is written in matrix form:
- `B : E → L` evaluates the second coefficients;
- `C : L → E` sums the output vectors;
- `X` and `Y` are commuting maps of the label space `L`, namely the diagonal matrices of the first coefficients at two inputs.

## Statements

- **`commuting_lift_difference_mem`** holds over any commutative ring. Suppose `C X B v = C B u` and `C Y B v = C B w`. Then `C Y B u − C X B w` lies in `CX(ker C) + CY(ker C)`.
  - The two vectors `X B v − B u` and `Y B v − B w` lie in `ker C`.
  - Since `X` and `Y` commute, `Y(X B v − B u) − X(Y B v − B w) = X B w − Y B u`.
- **`tangent_commuting_finrank`** holds over a field. It is the dimension count. Suppose:
  - `B(V) ⊆ ker C`;
  - a map `q` kills `C X B` and `C Y B` on `V`;
  - `W ⊆ qCX(ker C) + qCY(ker C)`.

  Then `dim W + 2 dim B(V) ≤ 2 dim ker C`. Each of `qCX` and `qCY` kills the subspace `B(V)` of `ker C`, so each image of `ker C` has dimension at most `dim ker C − dim B(V)`.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
