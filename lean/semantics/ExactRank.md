# Exclusion of the regular ten-label flat

[ExactRank.lean](../OctonionRank/Results/ExactRank.lean) proves, over every `[Field F] [CharP F 2] [IsAlgClosed F]`,

```lean
theorem zorn_no_regular_ten_flat : ZornNoRegularTenFlat F
```

`ZornNoRegularTenFlat F` ([ExclusionStatements.md](ExclusionStatements.md)) says that in a length-eighteen decomposition whose coefficients are six-wise independent in all three modes, no ten first coefficients span exactly six dimensions with a polar-regular two-dimensional annihilator. `zorn_no_eighteen` applies it in the case where some ten labels of some family span six dimensions, after moving that family to the first position ([UnconditionalExactRank.md](UnconditionalExactRank.md)).

The proof is `zorn_no_regular_ten_flat_of_remaining`, which adds the exclusion of a side of square type to the two remaining stages of [RegularTenFlatStages.md](RegularTenFlatStages.md). These are the exclusion of a side with a four-dimensional polar span and irreducible Pfaffian, which covers smooth and cone sides ([PairedQuadricExclusion.md](PairedQuadricExclusion.md)), and the exclusion of two common-factor sides, which reduces to a cuspidal quartic normal form and a polynomial contradiction ([CuspQuarticUnconditional.md](CuspQuarticUnconditional.md), [RegularTenFlatCuspTerminal.md](RegularTenFlatCuspTerminal.md)).

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/six_label_dependence.pdf)
