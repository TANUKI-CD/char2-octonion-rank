# Kernel of the exterior block

`homogeneousExteriorBlock n` sends a triple `(p₀,p₁,p₂)` of degree-`(n+1)` forms to the cross-product-type combinations `X_i p_j - X_j p_i` of degree `n+2`. `homogeneous_exterior_kernel_eq_radial_range` shows that its kernel is the radial image `{(X₀r, X₁r, X₂r) : deg r = n}`. `homogeneous_exterior_kernel_dimension` gives the kernel dimension `C(n+2,2)`. This is the exterior-product block of the symbolic Zorn multiplication on `⟨e₀,e₁,e₂⟩`. Used by GradedSingularThreeKernel.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
