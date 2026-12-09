# Degree formulae and quotient bounds for a rank-one Gale factorization

`gale_degree_assembly` is abstract and has no Zorn-specific input. Its premises:
- the cleared matrix factors as `h · f · q` with primitive homogeneous `f, q`;
- the matrices `B, C, G, Fm` satisfy the exactness `range B = ker G` and `range Cᵀ = ker Fmᵀ`, with `Fm` and `Gᵀ` injective, `C Fm = 0`, and `G B = 0`;
- the residue inclusions `ker G_J ≤ range Fm_J` hold;
- the graded slice-kernel dimension formulas `hLg`, `hLf` hold in all degrees `n ≥ 1`, with parameters `b_g`, `b_f`, and `|ι| = b_g + b_f + 1`.

Conclusions:
- `d_q + ∑ lossG = b_g` and `d_f + ∑ lossF = b_f`;
- `2 · dim(row quotient) ≤ d² + d + 2` on both sides in every degree;
- a group has nonzero residue iff `lossG + lossF + 1 = |J|`;
- every group satisfies `lossG + lossF ≤ |J| ≤ lossG + lossF + 1`;
- `h = c₀ ∏_{residue = 0} ell_j`.

The proof is elementary Hilbert-function bookkeeping. For each degree, `gale_side_quotient_bound` compares the graded kernel of `C ∘ diag(ell) ∘ B` with the row pairing of the primitive vector, using GradedGaleHilbert and GradedGaleResidueInjection. `gale_side_slope_form` then extracts the degree and the quotient bound from the resulting family of inequalities, which are linear in `n`. The upper bound `|J| ≤ lossG + lossF + 1` is the Sylvester inequality. Its lower bound and the pole characterization come from GaleResidue.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
