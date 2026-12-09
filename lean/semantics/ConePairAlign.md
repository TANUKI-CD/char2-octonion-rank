# The two cones coincide, and the identification lifts to a congruence

`conePf w = w₁² + w₂ w₃` is the Pfaffian `b² + c d` in cone coordinates (`b² = cd` up to sign, characteristic two); `pfBil`, `ConeNodes.n1Bil` are bilinear forms with diagonals `conePf` and `c L₂ + d L₃`.

`ConeNodes.similitude`: let `N` (first side, in a chart) and `N₂` be node data and `Pm` a linear automorphism of `F⁴` with `N₂.w t = Pm (N.w t)` for all labels. Then `conePf ∘ Pm = l · conePf` for some `l ≠ 0`. In other words, if both sides have a cone, the two cones on `W` coincide. The proof is algebraic: `conePf ∘ Pm = l conePf + m (cL₂ + dL₃)` by `pencil_of_chart`; `v = Pm⁻¹ e₀` satisfies `conePf(Pm(v + w)) = conePf(Pm w)`; and `v` lies on both quadrics of the first pencil because their pull-backs by `Pm⁻¹` vanish at the second nodes, hence at the second vertex (`vertex_of_nodes` for `N₂`). Comparing the two sides in the directions `e₀` and `e₃` forces `m = 0` (otherwise `v` would be a ruling point at `x = z` with `B(z) ≠ 0`, or `v = 0`). Finally `l ≠ 0` since `Pm` is onto.

`exists_coneZ_of_similitude`: every linear automorphism `Pm` of `F⁴` with `conePf ∘ Pm = l conePf`, `l ≠ 0`, equals `coneMap p q r s ν e₀₀ e₀₁ e₁₀ e₁₁` with `ν ≠ 0`, `q r + p s ≠ 0`. The similitude fixes the vertex line and the `(b,c,d)`-part is determined by its `(c,d)` block `M'`; one takes `p, q, r, s` as square roots of the entries of `M'/ν` (algebraically closed field; square roots in characteristic two are unique, so the `b`-row matches automatically) and solves for `E` linearly. In other words, the common cone identification lifts to a congruence of the factor spaces (Frobenius-twisted action of `P` on the mixed block, shear `E` for the `a`-row).

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
