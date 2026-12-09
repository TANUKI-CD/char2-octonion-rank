# Coordinate vectors over the dual numbers

[Lean source](../OctonionRank/LowerBound/DualNumberVectors.lean)

`F[ε]` is Mathlib's ring of dual numbers `F ⊕ Fε` with `ε² = 0`. The module works with coordinate vectors `ι → F[ε]` and has no octonion content. It is used in [DualTangentMixedPair.md](DualTangentMixedPair.md) to apply a calculation at a first-order point `p + εq`.

## Definitions

- `residue v` and `tangent v` take the `F`-part and the `ε`-coefficient of each coordinate, so `v = constant (residue v) + infinitesimal (tangent v)`.
- `constant v` and `infinitesimal v` embed `ι → F` as `v` and as `εv`.

The lemmas `residue_constant`, `residue_infinitesimal`, `residue_add`, `residue_sub`, `infinitesimal_injective`, `infinitesimal_tangent_eq`, and `eps_smul` are the coordinatewise identities these names suggest. For example, a vector with zero residue is `ε` times its tangent, and `ε • v = infinitesimal (residue v)`.

`map_infinitesimal` concerns an `F[ε]`-linear map `f` that reduces to an `F`-linear `f₀`, meaning `residue (f v) = f₀ (residue v)` for every `v`. Such an `f` sends `εv` to `ε f₀(v)`.

## Lifting statements

- **`exact_lift`.** Let `A` and `B` be `F[ε]`-linear maps that reduce to `A₀` and `B₀`, with `B ∘ A = 0` and `ker B₀ ⊆ range A₀`. Then `ker B ⊆ range A`.
  - Given `v` with `Bv = 0`, choose `u₀` with `A₀u₀ = residue v` and subtract `A(constant u₀)`.
  - The difference has zero residue, so it is `εt` for a vector `t` over `F`.
  - By `map_infinitesimal`, `B(εt) = ε B₀(t)`, so `t ∈ ker B₀ ⊆ range A₀`, and `εt` lies in the range of `A`.
  - This is the statement "a complex that is exact after reduction is exact before reduction", in the form needed here.
- **`columns_annihilated_in_range`.** The hypotheses are:
  - `A`, `B`, and `Q` reduce to `A₀`, `B₀`, and `Q₀`;
  - `A₀` is injective, `B₀ ∘ Q₀` is surjective, and `B₀ ∘ A₀ = 0`;
  - `range A ⊆ range Q`;
  - every `v ∈ range Q` with `Bv = 0` lies in `range A`.

  The conclusion is `B(Au) = 0` for every `u`. In the application, `A` has two columns, `B` has two rows, and `Q` is left multiplication by a conjugate. The statement says that the two-column relation established over `F` persists over `F[ε]`.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
