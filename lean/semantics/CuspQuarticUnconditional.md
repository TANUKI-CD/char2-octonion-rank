# Cuspidal normal form (unconditional)

Module: `CuspQuarticUnconditional`. It imports `CuspQuarticFinal` and `CoincidentReduceMain`.

* `cuspQuartic_no_coincident_scroll : CuspQuarticNoCoincidentScroll F` is `CuspCore.coincident_false`.
* `regularTenFlat_cuspidal_normal_form [CharP F 2] [IsAlgClosed F] : RegularTenFlatCuspidalNormalForm F` is the interface Prop of `RegularTenFlatCuspStatement`, proved from the decomposition data alone. Axioms: propext, Classical.choice, Quot.sound.

It formalizes the statement recorded in `RegularTenFlatCuspStatement.md`. For the proof see `CuspQuarticMain.md` and `CuspQuarticBridge.md`; it does not use the diagonal blocks.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
