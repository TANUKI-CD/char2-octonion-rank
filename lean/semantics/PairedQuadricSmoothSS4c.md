# Exclusion of the semisimple twist with nonunit multiplier

Modules `PairedQuadricSmoothSS4b` and `PairedQuadricSmoothSS4c`.
[Lean source (SS4b)](../OctonionRank/LowerBound/PairedQuadricSmoothSS4b.lean),
[Lean source (SS4c)](../OctonionRank/LowerBound/PairedQuadricSmoothSS4c.lean)

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
Place in the overall argument: [PairedQuadricSmoothCore.md](PairedQuadricSmoothCore.md), case
"Diagonal, `t t' ≠ 1`".

## Node equations (`PairedQuadricSmoothSS4b`)

* `wedge_of_ker`: two vectors in the kernel of a nonzero 2 × 2 matrix are proportional
  (`x₀y₁ = x₁y₀`).
* `ss_node_eqs`: at each node `s`, with `w = z_s`, the four rows of `B̃(w) flat2(u_s) = 0` are
  written out (the pencil `B̃` of [PairedQuadricSmoothSS2.md](PairedQuadricSmoothSS2.md)):
  * `E1`, `E2`: the two pure rows;
  * `E3`, `E4`: the two mixed rows, which involve only `u₀₁, u₁₀` because the mixed rows of `D`
    vanish on pure columns.

## Main theorem (`PairedQuadricSmoothSS4c`)

```lean
theorem SmoothPairCore.false_of_diag_nonunit [CharP F 2] [IsAlgClosed F] (hG : K.G = 1)
    (t t' : F) (htt : t ≠ t') (h1 : t * t' ≠ 1) (hH : K.H = !![t, 0; 0, t']) : False
```

Meaning: in the smooth–smooth core, after normalizing `G = 1`, the twist `H` cannot be diagonal
with distinct eigenvalues and determinant different from one. In terms of `N₀ = H/σ`, this is the
case of `N₀` semisimple and nonscalar with `σ ≠ 1`. `t t' ≠ 0` follows from invertibility of `H`, and
`σ = √(tt')` is chosen inside the proof. The scalar case (`false_of_scalar`), the unit case
`tt' = 1` (`false_of_diag_unit`), and the Jordan case (`false_of_jordan`) are separate theorems.

## Proof

The inputs are:
* `R1–R3` (`ss_det_relations`);
* the nonzero quartic `P` of degree at most four (`ss_quartic`), whose roots contain the `z`-values
  of all chart nodes (`u₀₀ ≠ 0` or `u₁₁ ≠ 0`);
* the block equations `E1–E4`.

Fiber bounds over a value `w` of `z`:
* The mixed block of `B̃(w)` is never zero (`hMne`): otherwise `R2` gives `q σ² = 0`.
* `fib3`: at most three nodes with `z = w`, since they satisfy a nonzero mixed equation
  (`card_le_three_mixed`).
* `fib2`: at most two if the pure block of `B̃(w)` is nonzero (`card_le_two_mixed_pure`).
* `fib1`: at most one if moreover `X = 0`. Here `X = (x₀₀, x₀₁, x₁₀, x₁₁)` are the pure rows of `D`
  on the mixed columns. Then `B̃(w)` is block diagonal. Two nodes in the fiber have proportional
  pure parts and proportional mixed parts (`wedge_of_ker`), so they are polar-orthogonal for
  `det`, contradicting `polar_ne` ([PairedQuadricSmoothSS4a.md](PairedQuadricSmoothSS4a.md)).
* `hW0u`: at most one value `w` makes the whole pure block vanish (the set `W0`). Two such values
  would give `(w² + w + w'² + w')(t + t') = 0` and then `w = w'`.

Off-chart nodes: a node with `u₀₀ = u₁₁ = 0` is a multiple of `e₀₁` (set `OA`) or of `e₁₀` (set
`OB`), each of size at most one (`polar_ne`). An `OA` node forces `x₀₀ = x₁₀ = 0`, and an `OB` node
forces `x₀₁ = x₁₁ = 0`, by `E1, E2`.

The count, with `Z` the root set of `P`, `|Z| ≤ 4`:
* `X = 0`: chart nodes `≤ 3·|W0| + 1·|Wr| ≤ 6` and off-chart nodes `≤ 2`, total `≤ 8`.
* `X ≠ 0`: `OA` and `OB` are not both nonempty, so at most one off-chart node.
  * With no off-chart node: chart nodes `≤ 3 + 2·3 = 9`.
  * With one off-chart node `o`: the `W0` fiber together with `o` lies in a mixed hyperplane
    (`u₁₀ = 0` or `u₀₁ = 0`), so it has at most two chart nodes. Then chart nodes `≤ 2·4 = 8`,
    total `≤ 9`.

Every case gives fewer than ten nodes.
