# Verification of the rank theorem

This note explains how `OctonionRank.rank_eq_19_characteristicTwo` ([UnconditionalExactRank.lean](../OctonionRank/Results/UnconditionalExactRank.lean)) matches the theorem stated in the [README](../../README.md). It also explains how the lower-bound declaration `zorn_no_eighteen` is assembled from the rest of the library. The individual steps have their own notes, linked below.

## Common definitions

- **Vectors and tensors.** `Vec n K` is `Fin n → K`. A `Tensor 8 8 8 K` assigns to two input basis indices and one output index a coefficient in `K` ([Core.lean](../OctonionRank/Core.lean)).
- **Octonion coordinates.** Coordinates in `Vec 8 K` are ordered `(a, u₀, u₁, u₂, v₀, v₁, v₂, b)`, as in Zorn's vector-matrix model.
  - `zorn x y` is the product `(a,u,v,b)(c,x,y,d) = (ac + u·y, ax + du − v×y, cv + by + u×x, v·x + bd)`.
  - `zornNorm` is `ab − u·v`.
  - `zornPolar` is its polar form `ad + bc − u·y − v·x`.
  - `zornConjugate` is `(a,u,v,b) ↦ (b,−u,−v,a)`.
  - All are in [Zorn.lean](../OctonionRank/Zorn.lean) and [Algebra.lean](../OctonionRank/Algebra.lean).
- **The multiplication tensor.** `zornTensor i j o` is coordinate `o` of the product of basis vectors `i` and `j`. `eval_zornTensor` shows that the bilinear map of `zornTensor` is `zorn` on all inputs. Its coefficients are `0` and `±1`, so the same definition gives the tensor over every field, and over a field of characteristic two the signs are immaterial.
- **Decompositions and rank.** A `Decomposition T r` gives, for each of `r` labels, two input covectors `a t` and `b t` and an output vector `c t`, with `T i j o = Σ_t (a t i)(b t j)(c t o)` for every index triple.
  - `Decomposition.eval_eq` and `Decomposition.ofEval` show this is equivalent to `xy = Σ_t (a_t·x)(b_t·y) c_t` for all inputs.
  - The factors are unrestricted, so zero and proportional terms are allowed.
  - `tensorRank T` is the least `r` for which a decomposition exists. The set is nonempty (`canonicalDecomposition`), and the minimum is attained (`rank_hasDecomposition`).
  - This is ordinary tensor rank, not border rank or symmetric rank.

## The theorem

The README states: *For every field `K` of characteristic two, multiplication in the split octonion algebra over `K` has tensor rank 19.*

```lean
theorem rank_eq_19_characteristicTwo {K : Type*} [Field K] [CharP K 2] :
    tensorRank (zornTensor : Tensor 8 8 8 K) = 19
```

- `[Field K] [CharP K 2]` is "a field of characteristic two", with no other condition. This includes `ZMod 2`, every finite field of characteristic two, and every algebraically closed one.
- `zornTensor` over `K` is the multiplication tensor of the split octonions over `K`, in the basis above.
- `tensorRank` is the ordinary rank defined above.

The axioms of `rank_eq_19_characteristicTwo` and of `zorn_no_eighteen` are `propext`, `Classical.choice`, and `Quot.sound` ([Audit.lean](../Audit.lean)).

## Upper bound

`f2Decomposition` lists the 19 terms of [D19_F2.json](../../data/D19_F2.json) over `ZMod 2`. All 512 coefficient equations are checked by `decide` in the kernel. `rank_le_19_characteristicTwo` applies the ring map `ZMod 2 → K` to every coefficient. [Note](CharacteristicTwoUpper.md)

## Reduction to the algebraic closure of F₂

`rank_eq_19_characteristicTwo_of_no_eighteen` reduces the lower bound to one statement: no decomposition of length exactly 18 exists over `AlgebraicClosure (ZMod 2)`.
- A shorter decomposition over `K` is padded with zero terms to length 18.
- Its coefficients solve the cubic equations of length 18 over `ZMod 2`, so their ideal is proper.
- The weak Nullstellensatz (`hasDecomposition_over_algebraicallyClosed`) gives a solution over the algebraic closure of `ZMod 2`.

[Note](AlgebraicallyClosed.md)

## Excluding length 18

`zorn_no_eighteen` holds over every `[Field F] [CharP F 2] [IsAlgClosed F]`. Let `d` be a decomposition of length 18. Its three coefficient families are `d.a`, `d.b`, and `d.c`, and mode changes move any family into the first position ([ModeSymmetry.md](ModeSymmetry.md), [SixWiseFlatBasics.md](SixWiseFlatBasics.md)).

1. **Small circuits.** `zorn_no_five_circuit_unconditional`: every five first coefficients are independent. It rests on two support bounds:
   - `zorn_no_thirteen_label_singular_four`: no totally singular four-space is active on exactly thirteen labels.
   - `zorn_singular_three_uses_twelve`: every totally singular three-space is active on at least twelve labels.

   [Note](FivePencilNoFiveCircuit.md) · [Four-spaces](ThirteenSingularFourExclusion.md) · [Three-spaces](SingularThreeTwelveBound.md)
2. **Six-label circuits.**
   - `zorn_no_singular_six_circuit_unconditional`: no six-label circuit of first coefficients has a totally singular annihilator.
   - `zorn_circuit_conditions_all_modes` carries these conditions to all three families.
   - `zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six` excludes the reducible and smooth six-circuits, so every six coefficients are independent in each family (`ZornSixWise d`).

   [Singular case](SingularSixCircuitUnconditional.md) · [Reducible and smooth cases](SixCircuitComplete.md)
3. **Some ten labels span six dimensions.** By a mode change this happens in the first family.
   - `zorn_ten_flat_annihilator_regular`: the two-dimensional annihilator of the ten labels is polar-regular.
   - `zorn_no_regular_ten_flat` excludes such a flat. The two off-diagonal sides of the flat carry paired polar quadrics, and every pairing is ruled out:
     - [a side of square type](RegularTenFlatNoSquare.md);
     - [a smooth or cone side](PairedQuadricExclusion.md);
     - [two common-factor sides](RegularTenFlatCuspTerminal.md), which force a [cuspidal quartic normal form](CuspQuarticUnconditional.md).

   [Annihilator and stages](RegularTenFlatStages.md) · [Assembly](ExactRank.md)
4. **Every ten labels span at least seven dimensions** (`ZornNoTenFlat d`).
   - `zorn_no_second_short` excludes an input with exactly four active labels, in each mode by the mode changes. This gives `ZornNoShort d`. [Note](FourActiveExclusion.md)
   - `zorn_noTenFlat_impossible_of_no_short` then gives a contradiction. [Note](DeletedPlaneMixedPair.md) · [Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
     - The mixed covectors `M_b(c)(x) = b(x̄c)` satisfy `M_{b_i}(c_j) ∈ span{a_i, a_j}` for all labels `i` and `j`.
     - This forces `M_{b_i} − s M_{b_k}` to have rank at most two for some scalar `s`.
     - But it is left multiplication by a nonzero octonion up to isomorphism, so its rank is four or eight. [Note](MixedCoefficientRelations.md)

Steps 3 and 4 are exhaustive. Under six-wise independence any ten coefficients of a family span at least six dimensions. So either some ten span exactly six in some family, or every ten span at least seven in every family.

## Checking

From the repository root,

    bash code/replay_lean.sh

rebuilds every module of the library in import order into an empty directory (`.work/replay`, or `OCTONION_BUILD_DIR`). It then runs [Audit.lean](../Audit.lean), which prints the axioms of the main declarations. The README describes the toolchain.

## Run record

On 8 December 2026 `bash code/replay_lean.sh` ran with Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- It rebuilt all 651 Lean files, one module at a time, into an empty build directory. This count includes the umbrella module and `Audit.lean`.
- It finished without errors in 85 minutes.
- The audit printed 222 axiom reports, all within `propext`, `Classical.choice`, and `Quot.sound`. These include the reports for `OctonionRank.zorn_no_eighteen` and `OctonionRank.rank_eq_19_characteristicTwo`.
