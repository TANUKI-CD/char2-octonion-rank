# Jet charges bounded by the quotient dimensions

`rowPairing_range_le_jetVanishing`: if the coordinates of a primitive row vector vanish to order `s_x` at points `x`, then every value of its row pairing in degree `n + d` lies in the jet-vanishing subspace. `gale_jet_charge_bound` combines this with `jet_codim_lower` in a degree large enough that `∑ s_x ≤ D`. It gives `2 ∑ C(s_x+1,2) ≤ d² + d + 2` whenever the row quotient satisfies the bound from GaleDegrees. `gale_pole_charge_bound` assembles the pointwise orders (G3, SingularSixCircuitPointOrders) and the two jet bounds. For every finite set of pairwise non-proportional nonzero points it produces `s_q, s_f` with (pole lines through `x`) `≤ s_f + s_q + 1` and the two charge inequalities. `finrank_quotient_antitone` is a small dimension lemma.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
