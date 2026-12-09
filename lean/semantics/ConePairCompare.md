# Two cone sides with the same nodes have the same last diagonal coefficient

`ConeNodes.compare_last`: let `N₁ N₂ : ConeNodes F` with the same cone coordinates (`N₂.w t = N₁.w t` for all `t`), and `N₁` in a ruling chart (`α₃ ≠ 0`, all nodes finite, `nx` injective, `A(z) = 0 → B(z) ≠ 0`; `F` algebraically closed of characteristic two). Then for every label `t`, `N₂.L (N₂.w t) 3 = N₁.L (N₁.w t) 3`, i.e. the entries `D₃₃` of the two dyads at each node agree.

Proof, purely with polynomials: the first splitting equations of both sides give `A₂ B + A B₂ = 0` at the ten nodes (degree `≤ 6`), hence identically; evaluating at the double root `z` of `A` gives `A₂ = μ A`, then `B₂ = μ B`, and comparing coefficients `L₂,₃ = μ L₁,₃ + δ c`, `L₂,₂ = μ L₁,₂ + δ d` on the nodes. The difference of the second splitting equations, multiplied by `A²`, is a polynomial of degree `≤ 8` vanishing at the nodes, hence zero; its value at `z` gives `δ = 0` and its derivative at `z` gives `μ = 1`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
