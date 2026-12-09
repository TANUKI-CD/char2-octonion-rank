# Dyad independence in a minimal decomposition

[Lean source](../OctonionRank/LowerBound/DyadIndependence.lean)

For each original term, the dyad records the product of its second coefficient and its output coefficient. This is the rank-one matrix that multiplies the first linear form. If these dyads have a relation, select a label whose relation coefficient is nonzero. Subtract from each first coefficient the first coefficient of that label weighted by the corresponding relation coefficient ratio. Every tensor coefficient stays the same by the relation, and the selected first coefficient becomes zero. Deleting that term gives a shorter decomposition. Therefore minimality implies linear independence of the full labeled dyad family.
