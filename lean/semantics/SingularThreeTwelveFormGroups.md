# Groups of proportional forms

[SingularThreeTwelveFormGroups.lean](../OctonionRank/LowerBound/SingularThreeTwelveFormGroups.lean).

This module is general: any finite `ι` and nonzero forms `α : ι → (F³)*`. The definitions `formGroup α i` (labels with form proportional to `α i`) and `formGroups α` come from SingularSixCircuitPoleBound. Proportionality is an equivalence relation on nonzero forms. The lemmas spell this out:
- `mem_formGroup_iff`, `self_mem_formGroup`, `formGroup_eq_of_mem`.
- `mem_group_iff`: `i ∈ J ↔ formGroup α i = J`.
- `formGroups_disjoint`: distinct groups are disjoint.
- `sum_card_formGroups`: the group sizes add up to `card ι`.
- `proportional_of_mem_group`: members are related by a nonzero factor.
- `sum_ge_two_cases` is a small counting lemma: if a sum of naturals is at least two, one term is at least two or two distinct terms are positive.
Each group is a line counted with multiplicity, and the group's size is that multiplicity.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
