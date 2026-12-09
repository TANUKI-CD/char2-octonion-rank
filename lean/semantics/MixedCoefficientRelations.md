# Mixed covectors and the final rank contradiction

[Lean source](../OctonionRank/LowerBound/MixedCoefficientRelations.lean) · [Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)

## The mixed covector

For `b, c ∈ Vec 8 F`, `mixedCoefficient b c` is the first covector `M_b(c)` with

```lean
theorem dot_mixedCoefficient (b c x : Vec 8 F) :
    dot (mixedCoefficient b c) x = dot b (zorn (zornConjugate x) c)
```

that is, `M_b(c)(x) = b(x̄c)`. It is linear in `c` (as a linear map) and in `b` (`mixedCoefficient_sub`).

`finrank_mixedCoefficient_range` says that for `b ≠ 0`, the map `c ↦ M_b(c)` has rank four or eight.
- It is left multiplication by the octonion `b♭` dual to `b` under the polar form, composed with invertible coordinate changes (conjugation and `polarDualCoordinates`).
- Left multiplication has rank four at a null octonion and eight otherwise.

## The contradiction

```lean
theorem mixed_coefficients_impossible [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    (hm : ∀ i j, mixedCoefficient (d.b i) (d.c j) ∈ labelSpan (F := F) d.a {i, j}) : False
```

The hypothesis `hm` is the relation `M_{b_i}(c_j) ∈ span{a_i, a_j}` for all labels `i` and `j`, including `i = j`. It is proved in [DeletedPlaneMixedPair.md](DeletedPlaneMixedPair.md).

1. **Every `M_{b_i}` is invertible** (`mixedCoefficient_isBijective`).
   - Suppose `M_{b_i}` had rank four.
   - The labels `j` with `M_{b_i}(c_j) ∉ span{a_i}` have `a_j` in the range of `M_{b_i}` plus `span{a_i}`, a space of dimension at most five.
   - By six-wise independence there are at most five such labels.
   - The other at least thirteen output vectors would then be mapped into `span{a_i}`. But any eleven of them span `Vec 8 F` ([NoShortSupport.md](NoShortSupport.md)).
2. **Quotients.** Fix two labels, `0` and `1` in the Lean proof. Pass to the quotients by `span{c₀, c₁}` and `span{a₀, a₁}`, both two-dimensional. `M_{b₀}` and `M_{b₁}` map the first into the second, so both induce isomorphisms of the six-dimensional quotients.
3. **Eigenvectors.** Let `f = M̄_{b₀} M̄_{b₁}⁻¹`.
   - Each of the sixteen remaining labels `j` gives `M_{b₀}(c_j) ≡ β a_j` and `M_{b₁}(c_j) ≡ κ a_j` with `κ ≠ 0`.
   - So the image of `a_j` is an eigenvector of `f`.
4. **`f` is a scalar** (`scalar_of_eigenlabels`).
   - Any nine of the sixteen images span the quotient.
   - Any eight span at least five dimensions, since no ten labels span six.
   - If two eigenvalues occurred, the label set would split into two groups with independent spans. One group would have at least nine labels and span everything, or both would have eight and span at least five each, which is too much in dimension six.
5. **Final rank count.** `f = s · id` means that `M_{b₀} − s M_{b₁} = M_{b₀ − s b₁}` induces zero from `Vec 8 F / span{c₀, c₁}` to `Vec 8 F / span{a₀, a₁}`. So its range lies in `span{a₀, a₁}`, and it has rank at most two. But `b₀ − s b₁ ≠ 0` by independence, so its rank is four or eight.
