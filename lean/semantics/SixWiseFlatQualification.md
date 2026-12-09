# Active labels of a rescaled input

[SixWiseFlatQualification.lean](../OctonionRank/LowerBound/SixWiseFlatQualification.lean) contains one lemma.

`activeVectorLabels_smul`: for coefficient vectors `v`, a nonzero scalar `s`, and an input `x`, the labels active at `s • x` are those active at `x`. The pairing `dot (v t) (s • x)` equals `s * dot (v t) x`, which vanishes exactly when `dot (v t) x` does. [FourActiveExclusion.md](FourActiveExclusion.md) uses it to rescale inputs without changing their supports.
