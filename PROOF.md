# The written proofs

The [README](README.md) states the two main theorems, that split octonion multiplication has tensor rank 19 and border rank 16 over every field of characteristic two, and explains why they are true. This document is a guide to the written proofs in [proofs/](proofs), in the order in which the argument uses them. Each note states its results precisely, proves them, and names the Lean declarations that formalize them. The written proofs follow the Lean proofs, and where a note proves a step by a different but equivalent argument, it says so. The verification notes in [lean/semantics](lean/semantics) explain how each formal statement matches the corresponding mathematical claim.

## Tensor rank 19

**The upper bound.** The 19-term decomposition over F_2 and its extension to every field of characteristic two are explained in the README and in the verification note [CharacteristicTwoUpper.md](lean/semantics/CharacteristicTwoUpper.md). The Lean kernel checks the decomposition coefficient by coefficient, so no separate written proof is needed.

**Restrictions and the lower bound 18.** [Restrictions of the first input and the lower bound eighteen](proofs/lower_bound_eighteen.pdf) proves the restriction bounds that the whole lower-bound argument is built on. Restricting the first input to a plane leaves rank at least 8, and restricting it to a subspace with a non-null vector and an orthogonal null vector leaves rank at least 12. Restricting it to a four-dimensional subspace on which the polar form is nondegenerate leaves rank at least 14. The note then shows that every decomposition has four first coefficients vanishing on a subspace of the last kind, which gives rank at least 18 (`OctonionRank.rank_ge_18_characteristicTwo`).

**Reduction to one field.** A decomposition with at most 18 terms over any field of characteristic two gives one with exactly 18 terms over the algebraic closure of F_2, by the weak Nullstellensatz. This step is short and is explained in the README and in [AlgebraicallyClosed.md](lean/semantics/AlgebraicallyClosed.md). From here on, every note works with a hypothetical decomposition of length 18 over an algebraically closed field of characteristic two, and the goal is a contradiction.

**Support bounds for totally singular subspaces.** The first consequences of having only 18 terms are lower bounds on the number of labels active on a totally singular subspace of inputs:
- [Totally singular four-spaces with thirteen active labels](proofs/totally_singular_four_space_exclusion.pdf) shows that no totally singular four-space is active on exactly thirteen labels (`OctonionRank.zorn_no_thirteen_label_singular_four`). It relies on [Nine-term decompositions of the four-dimensional exterior product](proofs/one_seven_independent.pdf).
- [Totally singular three-spaces are active on twelve labels](proofs/singular_three_space_gale_poles.pdf) proves exactly that (`OctonionRank.zorn_singular_three_uses_twelve`), through a graded pole bound.

**Small circuits.** A circuit is a minimal dependent set of coefficients, and these notes show that no circuit has at most six elements in any family:
- [A second-order obstruction at a null radical input](proofs/null_radical_schur_obstruction.pdf) gives the label counts at a null input in the radical of the polar form, which the circuit arguments use repeatedly.
- [Twelve-term singular restrictions and four-element circuits](proofs/twelve_singular_and_four_circuits.pdf) treats restrictions to totally singular three-spaces with twelve active labels and excludes four-element circuits.
- [No five dependent first coefficients](proofs/five_circuit_compression.pdf) excludes five-element circuits (`OctonionRank.zorn_no_five_circuit_unconditional`).
- The annihilator of a six-element circuit is a three-dimensional subspace on which the norm is totally singular, reducible, or smooth, and one note treats each case:
  - [Totally singular annihilators of six-element circuits](proofs/singular_six_circuit_supports.pdf) (`OctonionRank.zorn_no_singular_six_circuit_unconditional`);
  - [Six-circuits whose annihilator has a null radical](proofs/reducible_six_circuit.pdf);
  - [Six-circuits with a smooth annihilator](proofs/smooth_six_circuit_two_short_roots.pdf), which also assembles the three cases into six-wise independence in every family (`OctonionRank.zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six`).

**Two cases on ten labels.** Once every six coefficients of each family are independent, any ten coefficients span at least six dimensions. [Six-label independence and the ten-label flat](proofs/six_label_independence_and_maximal_flats.pdf) develops the consequences of this independence: the activity of null inputs, the uniqueness and support intersections of inputs active on four labels, and the structure of a set of ten labels whose coefficients span exactly six dimensions. Such a set is a *ten-label flat*. The proof then splits according to whether a flat exists.

**The case of a ten-label flat.** The annihilator of a flat is a plane on which the polar form is nondegenerate, and the decomposition splits into two sides that carry paired quadrics. The following notes exclude every possible pair of sides, which together give `OctonionRank.zorn_no_regular_ten_flat`:
- [The annihilator of a ten-label flat and the polar images of its sides](proofs/maximal_flat_polar_obstructions.pdf) classifies the polar images of the two sides.
- [Paired quadrics of a regular ten-label flat](proofs/regular_pencil_paired_quadrics.pdf) excludes sides of square type and reduces the remaining cases.
- Three notes exclude the pairs of smooth and cone sides: [Two paired smooth quadrics](proofs/smooth_polar_pair_exclusion.pdf), [Two paired quadric cones](proofs/cone_polar_pair_exclusion.pdf), and [A quadric cone paired with a common factor](proofs/cone_with_common_factor_exclusion.pdf).
- Three notes treat two sides of common-factor type:
  - [Two common-factor sides: label parameters and the coincident case](proofs/common_factor_diagonal_obstruction.pdf) attaches a parameter to each label and excludes the coincident case.
  - [The cuspidal quartic of two common-factor sides](proofs/common_factor_quartic_intersection.pdf) shows that the labels lie on a cuspidal quartic curve in a normal form.
  - [The polynomial contradiction for two cuspidal sides](proofs/six_label_dependence.pdf) shows that a polynomial of degree at most eight would vanish at ten distinct points.

**The case without a ten-label flat.** [Decompositions in which every ten labels span seven dimensions](proofs/no_ten_flat_mixed_covectors.pdf) treats the remaining case. It shows that no input is active on exactly four labels (`OctonionRank.SixWiseFlat.zorn_no_second_short`). It then derives the relations M_(β_i)(γ_j) ∈ span(α_i, α_j) for the linear forms M_b(c)(x) = b(x̄c), and shows that they force a nonzero map of rank four or eight to have rank at most two (`OctonionRank.SixWiseFlat.mixed_coefficients_impossible`).

The two cases together exclude decompositions with 18 terms, which is `OctonionRank.zorn_no_eighteen`, and with the upper bound they give `OctonionRank.rank_eq_19_characteristicTwo`. [Verification note](lean/semantics/UnconditionalExactRank.md)

## Border rank 16

- [A degeneration of split octonion multiplication with sixteen terms](proofs/border_rank_degeneration.pdf) proves the upper bound (`OctonionRank.borderRank_le_16_characteristicTwo`). It labels the coordinates by four-bit strings, which makes the product a restriction of the multiplication of the group algebra of (Z/2)^4, and deforms that algebra into a product of sixteen fields.
- [The border rank of split octonion multiplication in characteristic two](proofs/border_apolarity.pdf) proves the lower bound (`OctonionRank.zorn_not_borderRankLE_fifteen`) and assembles both theorems (`OctonionRank.borderRank_eq_16_characteristicTwo` and `OctonionRank.zorn_least_laurent_length`). It derives the incidence conditions of border apolarity from a generic sum of fifteen pure tensors, chooses the incidence spaces invariant under a triangular group of symmetries, and classifies them with finite certificates checked in Lean.

[Verification note](lean/semantics/ExactBorderRank.md)
