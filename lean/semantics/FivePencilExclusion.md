# The null-pencil residual of the five-circuit exclusion

[Lean source](../OctonionRank/LowerBound/FivePencilExclusion.lean)

All statements are over `[Field F] [CharP F 2] [IsAlgClosed F]` (the auxiliary lemmas need only `IsAlgClosed`, for `Infinite F`), for a length-eighteen decomposition `d` of the Zorn tensor. Here `zorn x y = Σ_t a_t(x) b_t(y) c_t` with `a_t(x) = dot (d.a t) x`. The support `S = subspaceSupport d.a P` is the set of labels whose first form does not vanish identically on `P`. Labels are counted individually, so proportional labels count with multiplicity.

## Main results

* `zorn_five_circuit_null_pencil (h13) (h12) : ZornFiveCircuitNullPencil F`. For every five-label `E` with `finrank (labelSpan d.a E) ≠ 5` and every two-dimensional totally singular `P ≤ labelKernel d.a E`, `10 ≤ (subspaceSupport d.a P).card`. The statement `ZornFiveCircuitNullPencil` is defined in FiveCircuitExclusion.lean.
* `zorn_no_five_circuit_of_singular_bounds (h13) (h12) : ZornNoFiveCircuit F`. This is `zorn_no_five_circuit_of_null_pencil` with the residual supplied.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Proof

The FiveCircuit modules reduce the case in which four or five central labels are collinear to the present statement. The argument here does not use the central labels, null activities, or six-circuits.

* `fivePencil_zorn_expand`, `fivePencil_left_kill`: every `p ∈ P` kills `Y = labelKernel d.b S` on the left. Labels in `S` vanish on `Y`, and labels outside `S` vanish on `P`.
* `fivePencil_second_kernel_products`: by `zorn_null_pencil_geometry`, `Y` lies in the two-dimensional common right kernel of `P`, so `rank b_S ≥ 6`. Every product `x y` with `y ∈ Y` lies in the pencil image `range L_p ⊔ range L_q`, which is contained in `labelSpan d.c S`.
* `fivePencil_sylvester`: `rank b_S + rank c_S ≤ 4 + |S|`. This is Sylvester's inequality at a point of `P` whose active labels are exactly `S` (`exists_pencil_input_realizing_support`). The null slice there has rank four.
* `fivePencil_second_rank_ne_six (h13) (h12)`: `rank b_S ≠ 6`. Take the frame of `E` (`five_frame_exists`). If its radical is totally singular, `five_frame_singular_radical_impossible` gives a contradiction. Otherwise there is `r ∈ R` with `N(r) ≠ 0`. If `rank b_S = 6`, then `Y` has dimension two with independent `y₁, y₂`. Let `Q = W y₁ + W y₂`. Then:
  * `dim Q = 4` (`FiveFrame.pencil_products_finrank`);
  * `Q ≤ labelSpan d.c S` (previous item);
  * `Q ≤ labelSpan d.c J`, where `J = (univ \ E) \ S`, because for `x ∈ W` and `y ∈ Y` the labels of `E` vanish at `x` and those of `S` at `y`;
  * `labelSpan d.c (univ \ E) = ⊤` (`FiveFrame.output_kernel_bot`, which comes from the invertible slice at `u + v`), and it is contained in `labelSpan d.c S ⊔ labelSpan d.c J`.

  Since `S ⊆ univ \ E` and `|univ \ E| = 13`, we have `|J| = 13 - |S|`. The dimension formula gives `8 + 4 ≤ rank c_S + |J| ≤ (|S| + 4 - 6) + (13 - |S|) = 11`, a contradiction.
* `fivePencil_second_rank_ge_seven`: hence `rank b_S ≥ 7`.
* `fivePencil_output_rank_ge_seven`: `rank c_S ≥ 7`. Apply the previous result to `D = d.toZornTrilinear.swapSecondThird.toCoordinate`, with `E` unchanged and `P' = conj(P)`. In `D`, first-mode zero patterns at `conj x` equal those of `d` at `x` (`zorn_swap_second_third_eval_a`), and `D.b t = polarDualCoordinates (d.c t)`. So `D` has the same support, the same dependence of `E`, a totally singular two-dimensional `P' ≤ labelKernel D.a E`, and `rank D.b S = rank d.c S` (`finrank_labelSpan_of_eval_zero_iff`).
* Final count: `14 ≤ rank b_S + rank c_S ≤ 4 + |S|`, so `|S| ≥ 10`.

The theorem is slightly stronger than needed. Inside a five-circuit annihilator, every totally singular pencil has rank at least seven in both opposing modes on its support. In particular, supports of sizes 8 and 9 are excluded without the six-activity exclusions, so there is no circularity with `ZornNoSingularSixCircuit`.

[Written proof](../../proofs/five_circuit_compression.pdf)
