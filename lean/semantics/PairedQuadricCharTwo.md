# The `char2_ring` normalization tactic

Module `PairedQuadricCharTwo`. [Lean source](../OctonionRank/LowerBound/PairedQuadricCharTwo.lean)

This module contains no mathematics of the paired-quadric argument. It provides a tactic used
throughout the `PairedQuadric*` modules (and the helper modules `ConePair*`, `SmoothDiagUnit*`,
`SmoothJordan*`) to close polynomial identities that hold only in characteristic two.

## Content

* The lemmas `CharTwoNorm.m2` through `CharTwoNorm.m64` rewrite `x * n` to `0` or `x` according
  to the parity of the numeral `n`, for `2 ≤ n ≤ 64`. They are proved from `(2 : F) = 0`
  (`CharTwo.two_eq_zero`) for any commutative ring with `[CharP F 2]`.
* `n2, n3, n4` reduce the bare numerals `2, 3, 4`; `neg` and `sub` rewrite `-x = x` and
  `x - y = x + y`.
* The macro `char2_ring` runs `ring_nf`, then `simp only` with these rewrites (and the trivial
  `add_zero`, `mul_one`, ... lemmas), then `ring_nf` again, and fails unless the goal is closed.
  The intended use is `linear_combination (norm := char2_ring) e`.

## Why it is sound

The tactic only rewrites with proved lemmas and closes goals by `ring_nf`, so every proof that uses
it is checked by the kernel in the usual way. It cannot prove anything false. Its only limitation
is incompleteness: a normal form with an integer coefficient larger than 64 would not be reduced,
and the tactic would then fail rather than succeed wrongly.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/smooth_polar_pair_exclusion.pdf) · [Written proof](../../proofs/cone_with_common_factor_exclusion.pdf)
