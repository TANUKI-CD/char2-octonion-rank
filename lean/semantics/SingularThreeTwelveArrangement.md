# Charge lower bounds for arrangements of nine, ten, or eleven lines

[SingularThreeTwelveArrangement.lean](../OctonionRank/LowerBound/SingularThreeTwelveArrangement.lean).

The setting is abstract: a finite set `L` of lines, a finite set `X` of points, and `T x ⊆ L`, the lines through `x`. The hypotheses are:
- `hSub`: `T x ⊆ L`;
- `hU`: two distinct points share at most one line;
- `hM`: two distinct lines meet in some point of `X`;
- `h7`: at most seven lines pass through any point.
The charge of a point with `m` lines is `poleBaseLengthCharge m = ⌊m²/4⌋`, as in PoleIncidenceCharges.

Theorems:
- `five_charge_eq`: `5 Σ charge = 3·C(|L|,2) + Σ chargeExcess`, where `chargeExcess m = 5⌊m²/4⌋ - 3·C(m,2)`. It is negative only for `m = 7` (value -3), and positive for `m ∈ {2,3,4}`.
- `line_partition`: the points on a line partition the remaining lines.
- `fan_points`: a line off a point `x₀` meets the lines through `x₀` at `|T x₀|` distinct points, each with at least two lines.
- `charge_eleven`: 33 ≤ Σ charge for 11 lines. At most one sevenfold point.
- `charge_ten`: 28 ≤ Σ charge for 10 lines. A sevenfold point gives seven fan points of excess at least 1. Otherwise, zero total excess forces every line through a sixfold point, and there is at most one sixfold point.
- `charge_nine`: 23 ≤ Σ charge for 9 lines. The proof splits on the maximal multiplicity: 7 and 6 via fans; 5 via fans together with `pole_arrangement_at_most_two_fivefold_points`; at most 4 via the line partition, since each point contributes `(m-1) ≤ 3·excess`.

These bounds are Proposition `prop:arrangement` of [singular_three_space_gale_poles.tex](../../proofs/singular_three_space_gale_poles.pdf).
