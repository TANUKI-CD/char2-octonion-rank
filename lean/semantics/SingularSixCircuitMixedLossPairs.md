# Pairs of groups with defects

[Written proof](../../proofs/singular_six_circuit_supports.pdf)

`IsPencilGroup d J`: `J` consists of local labels vanishing at two minor-independent points of `W`.
- `mixed_gloss_independent`: for pairwise disjoint pencil groups with `k_b(L\J_i) ≥ 2`, there are second inputs `v_i` killed by `L \ J_i`. Together with `y₀` they are linearly independent vectors of the scalar-pairing space.
- `mixed_gloss_at_most_three`: four such groups would give five independent vectors in a space of dimension at most four.
- `mixed_gloss_pair`: two such groups have `|J₁| + |J₂| ≥ 6`. The three-space spanned by `v₁, v₂, y₀` is totally singular and supported on at most `6 + |J₁| + |J₂|` labels, and `ZornSingularThreeUsesTwelve` requires twelve.
- `mixed_six_floss_pair` (six-term `y₀`): two pencil groups with `k_c ≥ 1` have `|J₁| + |J₂| ≥ 6`. Normalizing their circuit evaluations, the difference is a short null covector disjoint from `y₀`.
- `mixed_four_no_floss` (four-term `y₀`): a pencil group with at most two labels has `k_c = 0`.
