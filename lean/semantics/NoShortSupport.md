# No short inputs: spanning and activity bounds

[Lean source](../OctonionRank/LowerBound/NoShortSupport.lean)

The module works over `[Field F] [CharP F 2] [IsAlgClosed F]`, for a length-eighteen decomposition `d` of `zornTensor`. Activity follows the conventions of [SixWiseFlatBasics.md](SixWiseFlatBasics.md):
- a first input `x` is active at label `t` when `dot (d.a t) x ≠ 0`;
- a second input `y` is active at `t` when `dot (d.b t) y ≠ 0`;
- a third input `z` is active at `t` when `dot (d.c t) z ≠ 0`.

## The predicate

`ZornNoShort d` says that no nonzero input in any of the three modes has exactly four active labels. An input with four active labels is called short.

## Statements

- **`eleven_labels_span`.** Let `v : Fin 18 → Vec 8 F` be a family such that every nonzero input activates at least eight labels. Then every eleven or more labels span `Vec 8 F`. A nonzero vector annihilating eleven labels would activate at most seven.
- **`eleven_spans_of_no_short`.** Assume `ZornSixWise d` and `ZornNoShort d`. Then every eleven labels span all of `Vec 8 F` in each of the three families.
  - Under six-wise independence, a nonzero input activating fewer than eight labels is null and activates exactly four (`zorn_*_null_of_card_lt`, `zorn_sixWise_null_*_card`).
  - Such an input is short, so `eleven_labels_span` applies in every mode.
- **`twelve_active_of_no_short`.** Assume `ZornSixWise d`, `ZornNoTenFlat d`, and `ZornNoShort d`. Then every nonzero null first input activates at least twelve labels.
  - **At most ten active labels.** The count is four or ten (`zorn_null_first_card_four_or_ten`). Four is short. Ten gives a short second input (`zorn_ten_active_first_opposing_shorts`).
  - **Exactly eleven.** The second and third coefficients on those labels both span all of `Vec 8 F`.
  - At a null input, left multiplication has rank four, so those two spans have dimensions summing to at most `4 + 11` (`zorn_null_opposing_rank_sum`). That contradicts `8 + 8`.

These are the activity bounds used by [TangentMixedPair.md](TangentMixedPair.md), [RegularDeletionAvoidance.md](RegularDeletionAvoidance.md), and [MixedCoefficientRelations.md](MixedCoefficientRelations.md).

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
