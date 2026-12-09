# Cuspidal normal form, conditional on the coincident scroll

Module: `CuspQuarticFinal`.

* `CuspQuarticNoCoincidentScroll F := ∀ D : CuspCore F, D.Coincident → False`. This is a statement about abstract label data only. It is the conclusion of `CuspCore.coincident_false`.
* `exists_bridgeIn h hP hM` builds the bridge input for a canonical regular ten-label flat whose two sides both have common factors.
* `regularTenFlat_cuspidal_normal_form_of_no_coincident (hC) : RegularTenFlatCuspidalNormalForm F`. Proof: build `B`, then `D := exists_core B`, with `D.r = (regularTenFlatPairedData h).r`.
  * If `D.Coincident`, then `hC` gives the contradiction.
  * Otherwise `CuspCore.normal_form` gives covectors, `κ`, parameters, and scalars exactly as the interface requires. The `r` in the conclusion is the interface's `(regularTenFlatPairedData h).r`, rewritten along `D.r = P.r`.

The statement is exactly `RegularTenFlatCuspidalNormalForm`, with no weakening.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf) · [Written proof](../../proofs/common_factor_quartic_intersection.pdf)
