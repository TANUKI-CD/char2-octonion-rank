# One-dimensional contraction images

`zorn_null_first_orthogonal_contraction` fixes a nonzero null vector `p` and two opposing inputs. Each opposing input annihilates the slice at `p` when contracted with any input in the remaining mode. The resulting linear form in the first input is a scalar multiple of the norm polar form against `p`. The vector `w`, chosen with polar pairing one against `p`, evaluates the scalar. This follows from the null-slice kernel representation and the polarized composition identity.

The second and third mode statements use the same scalar factorization. They transport the opposing annihilator hypotheses by explicit conjugation and mode permutation.

`zorn_null_third_pencil_detects_second_input_outside` gives the nonvanishing needed in the first contraction. The polar right adjoint maps every second input annihilating the entire third pencil into the common kernel of two independent null generators, after conjugating the second input. This kernel has dimension two. If the second pencil of dimension two lay entirely in the annihilator, the additional annihilating input `y'` would belong to that same pencil. Its hypothesis of lying outside the pencil therefore gives a nonzero contraction.

[Written proof](../../proofs/reducible_six_circuit.pdf)
