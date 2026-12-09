# char2-octonion-rank

The tensor rank of a bilinear map is the least number of products, each of a linear form in the first input with a linear form in the second, from which the map can be computed when additions and scalar multiplications are free, and it is the basic measure of the multiplicative complexity of the map ([Bürgisser, Clausen, and Shokrollahi](https://doi.org/10.1007/978-3-662-03338-8), Chapter 14). The border rank is the corresponding count for approximate computation, in which the products may depend on a parameter t and the map is recovered in the limit t -> 0. This repository determines both quantities for the multiplication of the split octonions, the eight-dimensional algebra given by Zorn's vector-matrix product ([Springer and Veldkamp](https://doi.org/10.1007/978-3-662-12622-6)), over every field of characteristic two.

All of the following results are presented with complete Lean proofs:

- A decomposition with 19 terms over F_2 computes the product, and the same 19 terms compute it over every field of characteristic two, including every finite field F_(2^k) and the algebraic closure of F_2.
- No decomposition with 18 or fewer terms exists over any field of characteristic two, so the tensor rank is exactly 19 over each of these fields.
- A family of 16 terms over F_2(t) specializes to the product at t = 0, while no limit of sums of 15 terms equals it, even over the algebraic closure of F_2, so the border rank is exactly 16 over every field of characteristic two.

The proofs and their Lean formalizations were produced by the AI models Claude Opus 5.5, GPT-6.2 Sol, and GPT-6.2 Astra, working under the direction of the author, and build on searches with earlier versions of these models that began at the end of September 2026; the work was completed in early December 2026. The author has checked the statements of the main theorems and the Lean declarations that express them, but not the full Lean proofs. Since every proof is checked by the Lean kernel and the verification notes in [lean/semantics](lean/semantics) explain how each formal statement matches its mathematical claim, the correctness of the results rests on Lean and on this semantic matching, so the absence of a human review of the proofs does not diminish their certainty.

## Main results

Write T for the multiplication tensor of the split octonions in the basis above, and let K be a field of characteristic two.

**Theorem 1** (`OctonionRank.rank_eq_19_characteristicTwo` in [UnconditionalExactRank.lean](lean/OctonionRank/Results/UnconditionalExactRank.lean)). The tensor rank of T over K is 19.

**Theorem 2** (`OctonionRank.borderRank_eq_16_characteristicTwo` and `OctonionRank.zorn_least_laurent_length` in [Exact.lean](lean/OctonionRank/BorderRank/Exact.lean)). The border rank of T over K is 16, and the least length of a degeneration of T over K is also 16.

The verification notes for [Theorem 1](lean/semantics/UnconditionalExactRank.md) and [Theorem 2](lean/semantics/ExactBorderRank.md) explain how the formal statements match these sentences, the written proofs are collected in [proofs/](proofs) with a guide in [PROOF.md](PROOF.md), and both theorems depend only on the axioms `propext`, `Classical.choice`, and `Quot.sound`. Theorem 1 combines the 19-term decomposition with the exclusion of decompositions with 18 terms over the algebraic closure of F_2, and Theorem 2 combines a 16-term degeneration with an incidence argument that excludes border rank 15; both are described below.

## Repository map

| Path | Contents |
| :-- | :-- |
| [lean/OctonionRank/](lean/OctonionRank) | The Lean library, imported as a whole by [OctonionRank.lean](lean/OctonionRank.lean) |
| [lean/OctonionRank/Core.lean](lean/OctonionRank/Core.lean), [Zorn.lean](lean/OctonionRank/Zorn.lean) | Tensors, decompositions, tensor rank, and the Zorn product |
| [lean/OctonionRank/Results/](lean/OctonionRank/Results) | The main theorems and the assembly of their proofs |
| [lean/OctonionRank/LowerBound/](lean/OctonionRank/LowerBound) | The lower bound 18 and the exclusion of decompositions with 18 terms |
| [lean/OctonionRank/Reductions/](lean/OctonionRank/Reductions) | The reduction to the algebraic closure of F_2, restrictions, and scalar transport |
| [lean/OctonionRank/BorderRank/](lean/OctonionRank/BorderRank) | The degeneration, the incidence conditions, and the border-rank certificates |
| [lean/semantics/](lean/semantics) | Verification notes explaining how the Lean statements match the mathematics |
| [lean/Audit.lean](lean/Audit.lean) | Prints the axioms of the main declarations |
| [data/D19_F2.json](data/D19_F2.json) | The 19-term decomposition over F_2 |
| [code/](code) | The Lean replay scripts and the independent Python checks |
| [PROOF.md](PROOF.md) | A guide to the written proofs, in the order in which the argument uses them |
| [proofs/](proofs) | The written proofs of the individual steps |

The library also contains modules that the main theorems do not use, and the replay checks them as well. The results above live in these places, with all Lean paths under `lean/OctonionRank/`:

| Result | Lean declaration | Written proof | Verification note |
| :-- | :-- | :-- | :-- |
| Theorem 1 | `OctonionRank.rank_eq_19_characteristicTwo` in [Results/UnconditionalExactRank.lean](lean/OctonionRank/Results/UnconditionalExactRank.lean) | [PROOF.md](PROOF.md) | [UnconditionalExactRank.md](lean/semantics/UnconditionalExactRank.md) |
| Theorem 2 | `OctonionRank.borderRank_eq_16_characteristicTwo` and `OctonionRank.zorn_least_laurent_length` in [BorderRank/Exact.lean](lean/OctonionRank/BorderRank/Exact.lean) | [border_apolarity](proofs/border_apolarity.pdf) | [ExactBorderRank.md](lean/semantics/ExactBorderRank.md) |
| 19 terms over F_2 | `OctonionRank.rank_F2_le_19` in [Results/F2.lean](lean/OctonionRank/Results/F2.lean) | — | [CharacteristicTwoUpper.md](lean/semantics/CharacteristicTwoUpper.md) |
| 19 terms over every field of characteristic two | `OctonionRank.rank_le_19_characteristicTwo` in [Results/CharacteristicTwoUpper.lean](lean/OctonionRank/Results/CharacteristicTwoUpper.lean) | — | [CharacteristicTwoUpper.md](lean/semantics/CharacteristicTwoUpper.md) |
| Rank at least 14 on the standard quaternions | `OctonionRank.zorn_standard_quaternion_restriction_lower` in [LowerBound/QuaternionRestriction.lean](lean/OctonionRank/LowerBound/QuaternionRestriction.lean) | [lower_bound_eighteen](proofs/lower_bound_eighteen.pdf) | [QuaternionRestriction.md](lean/semantics/QuaternionRestriction.md) |
| Rank at least 14 on every regular four-space | `OctonionRank.zorn_regular_restriction_lower` in [LowerBound/RegularQuaternion.lean](lean/OctonionRank/LowerBound/RegularQuaternion.lean) | [lower_bound_eighteen](proofs/lower_bound_eighteen.pdf) | [UniformLower.md](lean/semantics/UniformLower.md) |
| Rank at least 18 | `OctonionRank.rank_ge_18_characteristicTwo` in [LowerBound/UniformLower.lean](lean/OctonionRank/LowerBound/UniformLower.lean) | [lower_bound_eighteen](proofs/lower_bound_eighteen.pdf) | [UniformLower.md](lean/semantics/UniformLower.md) |
| Reduction to the algebraic closure of F_2 | `OctonionRank.rank_eq_19_characteristicTwo_of_no_eighteen` in [Reductions/AlgebraicallyClosed.lean](lean/OctonionRank/Reductions/AlgebraicallyClosed.lean) | — | [AlgebraicallyClosed.md](lean/semantics/AlgebraicallyClosed.md) |
| Every five coefficients independent | `OctonionRank.zorn_no_five_circuit_unconditional` in [Results/FivePencilNoFiveCircuit.lean](lean/OctonionRank/Results/FivePencilNoFiveCircuit.lean) | [five_circuit_compression](proofs/five_circuit_compression.pdf) | [FivePencilNoFiveCircuit.md](lean/semantics/FivePencilNoFiveCircuit.md) |
| No six coefficients with a totally singular annihilator are dependent | `OctonionRank.zorn_no_singular_six_circuit_unconditional` in [LowerBound/SingularSixCircuitUnconditional.lean](lean/OctonionRank/LowerBound/SingularSixCircuitUnconditional.lean) | [singular_six_circuit_supports](proofs/singular_six_circuit_supports.pdf) | [SingularSixCircuitUnconditional.md](lean/semantics/SingularSixCircuitUnconditional.md) |
| Every six coefficients independent, in every family | `OctonionRank.zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six` in [LowerBound/SixCircuitComplete.lean](lean/OctonionRank/LowerBound/SixCircuitComplete.lean) | [smooth_six_circuit_two_short_roots](proofs/smooth_six_circuit_two_short_roots.pdf) | [SixCircuitComplete.md](lean/semantics/SixCircuitComplete.md) |
| No ten labels span six dimensions | `OctonionRank.SixWiseFlat.zorn_ten_flat_annihilator_regular` in [LowerBound/SixWiseFlatExclusion.lean](lean/OctonionRank/LowerBound/SixWiseFlatExclusion.lean) and `OctonionRank.zorn_no_regular_ten_flat` in [Results/ExactRank.lean](lean/OctonionRank/Results/ExactRank.lean) | [nine notes, listed in PROOF.md](PROOF.md#tensor-rank-19) | [RegularTenFlatStages.md](lean/semantics/RegularTenFlatStages.md) |
| No input active on exactly four labels | `OctonionRank.SixWiseFlat.zorn_no_second_short` in [LowerBound/FourActiveExclusion.lean](lean/OctonionRank/LowerBound/FourActiveExclusion.lean) | [no_ten_flat_mixed_covectors](proofs/no_ten_flat_mixed_covectors.pdf) | [FourActiveExclusion.md](lean/semantics/FourActiveExclusion.md) |
| Relations for the mixed forms M_(β_i)(γ_j) | `OctonionRank.SixWiseFlat.zorn_noTenFlat_impossible_of_no_short` in [LowerBound/DeletedPlaneMixedPair.lean](lean/OctonionRank/LowerBound/DeletedPlaneMixedPair.lean) | [no_ten_flat_mixed_covectors](proofs/no_ten_flat_mixed_covectors.pdf) | [DeletedPlaneMixedPair.md](lean/semantics/DeletedPlaneMixedPair.md) |
| The final rank contradiction | `OctonionRank.SixWiseFlat.mixed_coefficients_impossible` in [LowerBound/MixedCoefficientRelations.lean](lean/OctonionRank/LowerBound/MixedCoefficientRelations.lean) | [no_ten_flat_mixed_covectors](proofs/no_ten_flat_mixed_covectors.pdf) | [MixedCoefficientRelations.md](lean/semantics/MixedCoefficientRelations.md) |
| No 18 terms over an algebraically closed field of characteristic two | `OctonionRank.zorn_no_eighteen` in [Results/UnconditionalExactRank.lean](lean/OctonionRank/Results/UnconditionalExactRank.lean) | [PROOF.md](PROOF.md) | [UnconditionalExactRank.md](lean/semantics/UnconditionalExactRank.md) |
| Border rank at most 16 | `OctonionRank.borderRank_le_16_characteristicTwo` in [BorderRank/Degeneration.lean](lean/OctonionRank/BorderRank/Degeneration.lean) | [border_rank_degeneration](proofs/border_rank_degeneration.pdf) | [ExactBorderRank.md](lean/semantics/ExactBorderRank.md) |
| Border rank greater than 15 | `OctonionRank.zorn_not_borderRankLE_fifteen` in [BorderRank/Exact.lean](lean/OctonionRank/BorderRank/Exact.lean) | [border_apolarity](proofs/border_apolarity.pdf) | [ExactBorderRank.md](lean/semantics/ExactBorderRank.md) |

## Checking the proofs

The Lean proofs are checked with Lean 4.35.0, pinned in [lean-toolchain](lean-toolchain), against Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), as required by [lakefile.toml](lakefile.toml). From the repository root, the following commands fetch the compiled Mathlib and then check the whole library:

```sh
lake exe cache get
bash code/replay_lean.sh
```

The replay builds every module one at a time, in import order, into an empty directory, which is `.work/replay` unless `OCTONION_BUILD_DIR` names another, and then runs [Audit.lean](lean/Audit.lean), which prints the axioms of the main declarations. It takes about an hour and a half, and its single Lean process reaches a peak of about 4.9 GiB of memory. To check only the border-rank proof and its imports, run `bash code/replay_lean.sh OctonionRank.BorderRank.Exact`, and to use a separately installed Mathlib project or Lean binary, set `OCTONION_MATHLIB_PROJECT` or `OCTONION_LEAN_BIN`. Every declaration in the audit depends only on `propext`, `Classical.choice`, and `Quot.sound`, and no proof uses `sorry` or `native_decide`.

The following independent checks need only Python and its standard library. They check the 19-term decomposition, the 16-term degeneration, and the classification and intersection count of the border-rank lower bound.

```sh
python3 code/check_binary_witness.py
python3 code/check_degeneration.py
python3 code/check_border_apolarity.py
```

After a Lean module is added or renamed, `python3 code/update_registry.py` regenerates the umbrella module and the list of modules that the replay checks, and `python3 code/generate_border_certificate.py` regenerates the border-rank certificates from their tables.

## Verification status

On 8 December 2026 the replay rebuilt all 651 Lean files of the repository from an empty directory, and all 222 axiom reports of the audit used only `propext`, `Classical.choice`, and `Quot.sound`. A second agent, other than the one that wrote it, has reviewed the border-rank proof and its Lean files by hand and has checked that the pair spaces in its Lean certificate are exactly those found by `code/check_border_apolarity.py`.

## Tensor rank and the split octonions

Let U, V, and W be finite-dimensional vector spaces over a field K, and let mu: U x V -> W be bilinear. A decomposition of length r of mu is an identity

    mu(x, y) = α_1(x) β_1(y) γ_1 + ... + α_r(x) β_r(y) γ_r     for all x in U and y in V,

with linear forms α_t on U, linear forms β_t on V, and vectors γ_t in W, and the tensor rank of mu over K is the least length of such a decomposition. A decomposition over K remains one over every field containing K, so the rank can only decrease when the field is enlarged. The border rank of mu over K is the least r for which mu lies in the Zariski closure, taken over the algebraic closure of K, of the bilinear maps of tensor rank at most r. A degeneration of length r over K is a decomposition of length r over the field K((t)) of Laurent series whose sum has power-series coefficients and equals mu at t = 0, and its existence implies that the border rank is at most r.

Over any field K, Zorn's vector-matrix algebra is K^8, with elements written (a, u, v, b) for scalars a and b and vectors u and v in K^3, and with the product

    (a, u, v, b)(c, x, y, d) = (ac + u·y, ax + du - v×y, cv + by + u×x, v·x + bd),

where · and × are the dot and cross products on K^3. This is the split octonion algebra over K, with identity (1, 0, 0, 1), multiplicative norm N(a, u, v, b) = ab - u·v, and conjugation (a, u, v, b) -> (b, -u, -v, a), which satisfies x x̄ = N(x) 1. The polar form B(x, y) = N(x + y) - N(x) - N(y) of the norm is nondegenerate. The structure constants of the product are 0, 1, and -1, so its multiplication tensor T has the same 32 nonzero coefficients over every field, and over K it is the multiplication tensor of the split octonions over K.

In characteristic two the signs disappear, all 32 nonzero coefficients of T equal 1, and the product reads

    (a, u, v, b)(c, x, y, d) = (ac + u·y, ax + du + v×y, cv + by + u×x, v·x + bd).

Every octonion algebra over a finite field or an algebraically closed field is split, so over F_2, over every F_(2^k), and over the algebraic closure of F_2, the tensor T is the multiplication tensor of the octonions.


## The 19-term decomposition

The upper bound of Theorem 1 is an explicit decomposition with coefficients in F_2. Each bit string below lists the coefficients of a linear form or of a vector in the coordinates (a, u_0, u_1, u_2, v_0, v_1, v_2, b), and term t contributes (α_t·x)(β_t·y) γ_t to the product xy.

| t | α_t | β_t | γ_t |
| --: | :-: | :-: | :-: |
| 1 | `00000010` | `00001111` | `01000001` |
| 2 | `00101001` | `11000110` | `10101010` |
| 3 | `00000110` | `11011010` | `11101001` |
| 4 | `00001000` | `10000100` | `00010101` |
| 5 | `01010010` | `10000001` | `00011010` |
| 6 | `00100011` | `00110111` | `00101010` |
| 7 | `00111111` | `11000010` | `10001010` |
| 8 | `11011010` | `10000000` | `00011100` |
| 9 | `10100111` | `11110000` | `00100010` |
| 10 | `01000010` | `00001001` | `01011010` |
| 11 | `00000111` | `11111010` | `00100011` |
| 12 | `11110000` | `10100000` | `00000010` |
| 13 | `01000110` | `10011000` | `11011010` |
| 14 | `00000011` | `00111111` | `00101011` |
| 15 | `10011111` | `11000000` | `10001110` |
| 16 | `11000110` | `10010000` | `11011110` |
| 17 | `10000110` | `11010000` | `11101100` |
| 18 | `00001001` | `11000100` | `10101111` |
| 19 | `00110000` | `00100011` | `00001010` |

The terms are stored in [D19_F2.json](data/D19_F2.json), and together they satisfy the 512 coefficient equations T_ijk = Σ_t α_t,i β_t,j γ_t,k over F_2. In Lean, `OctonionRank.f2Decomposition` in [F2.lean](lean/OctonionRank/Results/F2.lean) states the 19 terms and the kernel checks all 512 equations by `decide`, which gives `OctonionRank.rank_F2_le_19`, and `python3 code/check_binary_witness.py` checks the table independently of Lean.

The same 19 terms decompose T over every field K of characteristic two, including the algebraic closure of F_2. Such a field contains F_2 as its prime field, and T has the same coefficients 0 and 1 over K as over F_2, so each of the 512 identities over F_2, read through the inclusion of F_2 into K, is the corresponding identity over K. In Lean, `OctonionRank.rank_le_19_characteristicTwo` in [CharacteristicTwoUpper.lean](lean/OctonionRank/Results/CharacteristicTwoUpper.lean) applies the ring map from `ZMod 2` to K to every coefficient, as its [verification note](lean/semantics/CharacteristicTwoUpper.md) explains.

## The lower bound 18

The lower bound comes from restricting the first input to a four-dimensional subspace H on which the polar form B is nondegenerate, where the restricted map H x K^8 -> K^8, (h, y) -> hy, has rank at least 14. For the standard quaternion subalgebra H_0 spanned by the coordinates a, u_0, v_0, and b, this restriction is the map (a, (c, d)) -> (ac, da) on 2x2 matrices, two matrix multiplications that share the input a. Two copies of Strassen's algorithm compute it with 14 terms, and a commuting-diagonal argument shows that no 13 terms do: after a change of coordinates in which every first coefficient takes the value 1 at one rank-one matrix, the two off-diagonal matrix units act through commuting diagonal matrices, and a dimension count gives at least 14 terms. Over an algebraically closed field, every such H is carried to H_0 by an autotopy, a triple (f, g, h) of invertible linear maps with f(x) g(y) = h(xy), and autotopies preserve the rank of restrictions; here f is a product of an even number of reflections, and each product of two reflections is the first component of an autotopy built from the Moufang identity. The two steps are `OctonionRank.zorn_standard_quaternion_restriction_lower` in [QuaternionRestriction.lean](lean/OctonionRank/LowerBound/QuaternionRestriction.lean) and `OctonionRank.zorn_regular_restriction_lower` in [RegularQuaternion.lean](lean/OctonionRank/LowerBound/RegularQuaternion.lean), with verification notes on the [quaternion restriction](lean/semantics/QuaternionRestriction.md) and on [its transport](lean/semantics/UniformLower.md).

Every decomposition of T has four first coefficients that vanish on such a subspace. The first coefficients α_t span all linear forms on the octonions, since an input x at which all of them vanish has x = x·1 = 0, and since B is nondegenerate each of them has the form α_t = B(a_t, ·) for a vector a_t. In characteristic two B(a_t, a_t) = 0, but because the a_t span the whole space, some two of them have B(a_s, a_t) ≠ 0 and so span a plane on which B is nondegenerate, and the projections of two more onto the orthogonal complement of that plane span a second such plane. The four corresponding first coefficients vanish on the orthogonal complement H of the two planes, which is a four-dimensional subspace on which B is nondegenerate, so restricting the first input to H removes at least four terms and leaves at least 14. Every decomposition therefore has at least 18 terms, which is `OctonionRank.rank_ge_18_characteristicTwo` in [UniformLower.lean](lean/OctonionRank/LowerBound/UniformLower.lean), for every field of characteristic two.

## No decomposition with 18 terms

The first step reduces the problem to a single field. A decomposition over K with at most 18 terms can be padded with zero terms to exactly 18, and its coefficients then solve a system of cubic equations with coefficients in F_2. Because the system has a solution over K, the ideal its equations generate is proper, and the weak Nullstellensatz gives a solution over the algebraic closure of F_2. It is therefore enough to show that no decomposition with exactly 18 terms exists over the algebraic closure of F_2, and `OctonionRank.rank_eq_19_characteristicTwo_of_no_eighteen` in [AlgebraicallyClosed.lean](lean/OctonionRank/Reductions/AlgebraicallyClosed.lean) makes this reduction, as its [verification note](lean/semantics/AlgebraicallyClosed.md) explains.

The proof that 18 terms cannot work exploits how tight the lower bound becomes. Call the terms of a decomposition its labels, call α_t, β_t, and γ_t the first, second, and third coefficients of label t, and say that label t is active at a first input x when α_t(x) ≠ 0. With only 18 labels, the argument of the previous section leaves no slack: a four-dimensional subspace on which B is nondegenerate is inactive on at most four labels, and the restriction to it needs all of the remaining 14. Since the second and third inputs play the role of the first after a cyclic change of the three coefficient families, every statement below holds in each family.

The first consequence is that small sets of coefficients are linearly independent. A dependence among five first coefficients would leave a large subspace of first inputs on which few labels are active, and bounds on the activity of totally singular subspaces, those on which N vanishes, exclude this: a totally singular three-space is active on at least twelve labels, and a totally singular four-space is never active on exactly thirteen. A finer analysis of six dependent coefficients, divided according to whether N on their annihilator is totally singular, reducible, or smooth, then shows that every six coefficients in each family are linearly independent. These are `OctonionRank.zorn_no_five_circuit_unconditional` in [FivePencilNoFiveCircuit.lean](lean/OctonionRank/Results/FivePencilNoFiveCircuit.lean) and `OctonionRank.zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six` in [SixCircuitComplete.lean](lean/OctonionRank/LowerBound/SixCircuitComplete.lean).

Six-wise independence means that any ten coefficients of a family span at least six dimensions, which leaves two cases: some ten labels span exactly six dimensions in some family, or every ten labels span at least seven dimensions in every family.

In the first case, the annihilator of the ten first coefficients is a plane on which B is nondegenerate, and over an algebraically closed field such a plane contains exactly two null lines. The decomposition then splits into two sides attached to these lines, each carrying a family of rank-one 4x4 matrices whose polar forms define a quadric, and every possible pair of sides is excluded: a side of square type, a smooth or cone side, and finally two sides whose quadrics share a linear factor, which force the labels onto a cuspidal quartic curve on which a polynomial of degree at most eight would vanish at ten distinct points without being zero. The annihilator is described by `OctonionRank.SixWiseFlat.zorn_ten_flat_annihilator_regular` in [SixWiseFlatExclusion.lean](lean/OctonionRank/LowerBound/SixWiseFlatExclusion.lean), and the case is excluded by `OctonionRank.zorn_no_regular_ten_flat` in [ExactRank.lean](lean/OctonionRank/Results/ExactRank.lean), whose [verification note](lean/semantics/RegularTenFlatStages.md) lists its stages.

In the second case, the proof first shows that no nonzero input is active on exactly four labels, since such an input would produce a three-dimensional space of tangent directions carried by too few labels, and it follows that every nonzero null input is active on at least twelve labels. For a linear form b and an octonion c, let M_b(c) be the linear form x -> b(x̄c). A tangent calculation on the planes annihilated by six labels shows that M_(β_i)(γ_j) lies in the span of α_i and α_j for all labels i and j. Passing to the quotients by two labels, these relations force M_(β_0) - s M_(β_1) = M_(β_0 - s β_1) to map every octonion into the span of α_0 and α_1 for some scalar s, so this map has rank at most two. On the other hand, for a nonzero linear form b the map c -> M_b(c) is, up to invertible changes of coordinates, left multiplication by the octonion dual to b under B, whose rank is four or eight, and β_0 - s β_1 is nonzero by independence. The three steps are `OctonionRank.SixWiseFlat.zorn_no_second_short` in [FourActiveExclusion.lean](lean/OctonionRank/LowerBound/FourActiveExclusion.lean), `OctonionRank.SixWiseFlat.zorn_noTenFlat_impossible_of_no_short` in [DeletedPlaneMixedPair.lean](lean/OctonionRank/LowerBound/DeletedPlaneMixedPair.lean), and `OctonionRank.SixWiseFlat.mixed_coefficients_impossible` in [MixedCoefficientRelations.lean](lean/OctonionRank/LowerBound/MixedCoefficientRelations.lean).

Both cases are impossible, so no decomposition has 18 terms. The whole argument is `OctonionRank.zorn_no_eighteen` in [UnconditionalExactRank.lean](lean/OctonionRank/Results/UnconditionalExactRank.lean), and its [verification note](lean/semantics/UnconditionalExactRank.md) lists every step with its Lean declaration and its own note.

## Border rank

The upper bound of Theorem 2 comes from the group (Z/2)^4 of four-bit strings under bitwise addition. The coordinates of the first input, the second input, and the output can be labeled by four-bit strings so that T has coefficient 1 exactly where the label of the output is the bitwise sum of the labels of the two inputs, which makes T a restriction of the multiplication of the group algebra of (Z/2)^4. Over F_2[t], the algebra with generators x_1, ..., x_4 and relations x_r^2 = t x_r specializes to this group algebra at t = 0, and for t ≠ 0 it is a product of 16 copies of the field, whose multiplication has rank 16. The same restriction therefore gives a degeneration of T of length 16 over F_2(t), which expands as a product of four two-term families, one for each bit, and which remains a degeneration over every field of characteristic two. This is `OctonionRank.borderRank_le_16_characteristicTwo` in [Degeneration.lean](lean/OctonionRank/BorderRank/Degeneration.lean), with the [explicit construction](proofs/border_rank_degeneration.pdf), and `python3 code/check_degeneration.py` checks it independently of Lean.

The lower bound uses border apolarity ([Buczyńska and Buczyński](https://doi.org/10.1215/00127094-2021-0048)). If T had border rank at most 15, each of the three pairs of tensor factors would carry a 15-dimensional space of pair tensors that contains the corresponding slices of T and satisfies two wedge-kernel conditions, and the three spaces, each extended by the missing factor, would meet in at least 15 dimensions. The spaces may be chosen invariant under a group of triangular symmetries of T, and under this invariance the slice and wedge-kernel conditions leave exactly six possible spaces for each pair. In all 6^3 = 216 triples the common intersection has dimension at most 14, which contradicts the required 15. This is `OctonionRank.zorn_not_borderRankLE_fifteen` in [Exact.lean](lean/OctonionRank/BorderRank/Exact.lean), with the [written proof](proofs/border_apolarity.pdf) and a [verification note](lean/semantics/ExactBorderRank.md), and `python3 code/check_border_apolarity.py` repeats the classification and the intersection count independently of Lean. In Lean, the conditions are obtained over a residue field by specializing a generic sum of 15 pure tensors along a valuation ring, and the finite case analysis is checked by the kernel for every field extension of F_2 at once.
