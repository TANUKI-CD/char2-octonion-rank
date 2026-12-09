# Bridge from linear forms to polynomial group data

`formPolynomial l` is the degree-one homogeneous polynomial of a linear form `l` on `F³`, with the right evaluation (`formPolynomial_eval`). It is prime when `l ≠ 0` (`formPolynomial_prime`, using LinearPolynomialPrime). It does not divide the form of a non-proportional `m` (`formPolynomial_not_dvd`).

`FormGrouping α` normalizes proportional nonzero forms. It provides a type `κ` of groups, a map `g : ι → κ`, a representative form for each group, and nonzero scales with `α i = scale i • form (g i)`. Distinct groups are non-proportional and every group is hit. `exists_formGrouping` constructs one. `exists_kernel_basis_matrix` and `ker_transpose_kernel_basis` produce Gale matrices: columns forming a basis of `ker A`, and then `ker Zᵀ = range Aᵀ`.
