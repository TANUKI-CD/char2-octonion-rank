# Binary support capacity within one block

[Lean source](../OctonionRank/LowerBound/BinarySupportCapacity.lean)

The function `classes` assigns each coordinate a block name. It represents every possible partition because there are at most as many blocks as coordinates. The finite set contains precisely the nonzero binary vectors whose true coordinates all have one block name. The hypothesis demands at least two occupied blocks. For three coordinates there are at most four such vectors. For four coordinates there are at most eight, and at equality a coordinate can be deleted with seven vectors surviving. The checked finite bounds concern only binary support patterns. The normalization that turns the written circuit coefficients into these patterns is a separate algebraic step.
