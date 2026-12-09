# No short input when every ten labels span seven dimensions

[Lean source](../OctonionRank/LowerBound/FourActiveExclusion.lean) · [Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)

```lean
theorem zorn_no_second_short (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {y : Vec 8 F} (hy : y ≠ 0) (hy4 : (activeVectorLabels d.b y).card = 4) : False
```

The theorem holds over `[Field F] [CharP F 2] [IsAlgClosed F]`, for a length-eighteen decomposition `d` of `zornTensor`. It says that when every six labels are independent and every ten span at least seven dimensions in each family, no nonzero second input has exactly four active labels.

`zorn_no_eighteen` applies it to the decomposition itself and to its two cyclic mode changes ([SixWiseFlatBasics.md](SixWiseFlatBasics.md)). That excludes short inputs in all three modes, which is `ZornNoShort d` ([NoShortSupport.md](NoShortSupport.md)).

## Proof

1. **The annihilator of the support.** Let `S` be the four labels active at `y`. Every `x` annihilated by the first coefficients on `S` has `xy = 0`, so `N(x) = 0`, and `labelKernel d.a S` is a totally singular four-space. By six-wise independence it equals the span of the polar normals of `S`.
2. **The anchor label.** Fix `t ∈ S`.
   - If some third input `z` is short, take `t` to be the unique label of `S` that is active at `z`. It is unique by `zorn_short_second_third_meet`, and the same for every short third input by `zorn_third_four_active_unique`.
   - Let `D` be the span of the normals of the other three labels of `S`. It is a totally singular three-space that does not contain the normal of `t`.
3. **The tangent three-space.** `tangent_selection_from_singular_three` ([SingularThreeTangentSelection.md](SingularThreeTangentSelection.md)) gives:
   - labels `i, j ∉ S`;
   - a null `x ∈ D`;
   - `y'` and `z'` with `B(y',z') = 1`, orthogonal to `D`;
   - all three killed by `a_i` and `a_j`.

   With `R = {i, j} ∪ (S \ {t})`, the space `span{x, y', z'}` is a tangent three-space in the annihilator of the five labels `R`.
4. **Activity at `x`.**
   - `x` is inactive on `S ∪ {i, j}`, so at most twelve labels are active.
   - With ten or fewer, the count is four or ten (`zorn_null_first_card_four_or_ten`).
     - Four is excluded by `zorn_short_first_second_meet`: a short first input meets the support of `y` in one label, but `x` is inactive on all of it.
     - Ten gives a short third input `z` whose annihilator contains `x` (`zorn_ten_active_first_opposing_shorts`).
   - The choice of `t` excludes the second case. The annihilators of `S` and of the support of `z` both contain `x` and the normal of `t`. Their intersection is at most a line, so `x` would be a multiple of that normal, which is not in `D`.
   - So at least eleven labels are active at `x`.
   - The third coefficients on them span `Vec 8 F`. Otherwise a third input would be short with `x` in its annihilator.
   - The second coefficients span exactly seven dimensions: at least seven because no ten labels span six, at most seven because `y` annihilates them.
5. **The inactive output.** `t ∉ R` is inactive at `x`, and `x̄ c_t = 0`. This follows from the polarized composition identity applied to `x`, a vector `w` of the annihilator of `R` with `a_t·w ≠ 0`, and `y`, using `xy = 0` and `B(x,w) = 0`.
6. **Contradiction.** `tangent_support_bound_with_one_kernel` ([TangentSupportBound.md](TangentSupportBound.md)).
