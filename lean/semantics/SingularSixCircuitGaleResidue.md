# Residues of the Gale comparison matrix along group lines

`galeGroupResidue g G Fm j` is the matrix `G_J Fm_J` restricted to the labels of the group `J = g⁻¹(j)`. `galeClearedMatrix_mod_group` shows that, modulo the form `ell j`, only the residue term of the cleared matrix survives. Thus a group with zero residue contributes its form to the common factor `h` (`group_form_dvd_common_factor`), and distinct prime forms with zero residue divide `h` together (`prod_group_forms_dvd`).

`galeGroupLossG` is `|J| - rank G_J` and `galeGroupRankF` is `rank Fm_J`. `galeGroup_residue_rank` assumes the residue inclusion `ker G_J ≤ range Fm_J`. It then shows `lossG ≤ rankF`, and that equality forces the residue to vanish.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
