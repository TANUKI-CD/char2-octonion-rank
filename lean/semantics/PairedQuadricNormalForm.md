# Smooth and cone normal forms of a four-dimensional polar span

Modules `PairedQuadricNormalForm` and `PairedQuadricSideNormal`.
[Lean source (NormalForm)](../OctonionRank/LowerBound/PairedQuadricNormalForm.lean),
[Lean source (SideNormal)](../OctonionRank/LowerBound/PairedQuadricSideNormal.lean)

## The two normal forms

* `stdWedge i j = eᵢ ∧ eⱼ`.
* `SmoothPolar M := M₀₁ = 0 ∧ M₂₃ = 0`. With `P = ⟨e₀, e₁⟩` and `Q = ⟨e₂, e₃⟩`, the alternating
  matrices satisfying this are exactly `P ∧ Q`, spanned by `e₀∧e₂, e₀∧e₃, e₁∧e₂, e₁∧e₃`. On this
  space `altPf = M₀₂M₁₃ + M₀₃M₁₂`, the determinant of the mixed block, a smooth quadric (the Segre
  quadric `ℙ¹ × ℙ¹`).
* `ConePolar M := M₂₃ = 0 ∧ M₀₂ = M₁₃`. These are the alternating matrices orthogonal (for
  `pfPolar`) to `e₀∧e₁` and to `e₀∧e₂ + e₁∧e₃`. They have coordinates
  `a = M₀₁, b = M₀₂ = M₁₃, c = M₀₃, d = M₁₂` and `altPf = b² + cd`, a quadric cone with vertex
  `e₀∧e₁`. The same coordinates are used by `ConeNodes` ([PairedQuadricNodes.md](PairedQuadricNodes.md)).

## Main theorem

```lean
theorem exists_polar_normal_form [CharP F 2] [IsAlgClosed F]
    (U : Submodule F (Matrix (Fin 4) (Fin 4) F)) (hU : U ≤ altSubmodule F)
    (h4 : finrank F U = 4)
    (hirr : ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F, ¬ ∀ M ∈ U, altPf M = l₁ M * l₂ M) :
    ∃ Z, IsUnit Z ∧ ((∀ M ∈ U, SmoothPolar (Z * M * Zᵀ)) ∨ (∀ M ∈ U, ConePolar (Z * M * Zᵀ)))
```

Meaning: a four-dimensional space of alternating matrices on which the Pfaffian does not factor
into two linear forms is congruent to a subspace of the smooth space or of the cone space.
Both target spaces have dimension four, so the congruent image *equals* `P ∧ Q` or the cone
space. `hirr` is the irreducibility of the Pfaffian quadric on `U`. Linear forms on `U` extend to
all matrices, so quantifying over forms on all 4 × 4 matrices is equivalent. The degenerate cases
`altPf|_U = 0` (take `l₁ = 0`) and `altPf|_U` a square are included in what `hirr` excludes, as
they should be in characteristic two.

## Proof

1. `exists_normals` gives two independent normals. Over an algebraically closed field the binary
   quadratic `altPf (t N₁ + N₂)` has a root, so some normal `w` is isotropic. By
   `exists_wedge_of_altPf_zero`, `w = a ∧ b`; complete to a basis and move `a, b` to `e₀, e₁`.
   Now every `M ∈ U` has `M₂₃ = pfPolar (e₀∧e₁) M = 0`. Let `m` be the transported second normal.
2. `normal_case_smooth` (case `m₂₃ ≠ 0`, the normal plane is regular): `w' = m + (altPf m / m₂₃) e₀∧e₁`
   is a second isotropic normal, a wedge `c ∧ d` with `det [e₀, e₁, c, d] = m₂₃ ≠ 0`. Sending
   `c, d` to `e₂, e₃` gives also `M₀₁ = pfPolar (e₂∧e₃) M = 0`.
3. `normal_case_cone` (case `m₂₃ = 0`, `δ = m₀₂m₁₃ + m₀₃m₁₂ ≠ 0`): the congruence `coneBlock m`,
   acting on `⟨e₂, e₃⟩` only, normalizes the mixed block of `m`, so that
   `pfPolar m' N = m₀₁N₂₃ + N₁₃ + N₀₂` (`coneBlock_pfPolar`). With `N₂₃ = 0` this gives
   `N₀₂ = N₁₃`. Here `δ` is the determinant of the mixed block of `m`.
4. `normal_case_reducible` (case `m₂₃ = 0`, `δ = 0`): explicit linear forms `L₁, L₂` with
   `altPf M = L₁ M · L₂ M` on `U`, contradicting `hirr`.

## Side version (`PairedQuadricSideNormal`)

```lean
theorem RegularSide.exists_side_normal_form [CharP F 2] [IsAlgClosed F]
    (h4 : finrank F s.polarSpan = 4)
    (hirr : ∀ l₁ l₂, ¬ ∀ M ∈ s.polarSpan, altPf M = l₁ M * l₂ M) :
    ∃ Z hZ, (∀ t, SmoothPolar (polarPart ((s.congr Z hZ).dyad t))) ∨
            (∀ t, ConePolar (polarPart ((s.congr Z hZ).dyad t)))
```

`s.congr Z hZ` is the side with factors `Z x_t, Z y_t` and evaluations `Z (s.A v) Zᵀ`. Its polar
parts are the congruent polar parts (`congr_polarPart`). So this is `exists_polar_normal_form`
applied to `U = s.polarSpan`, read on the ten generators. It is used in `PairedQuadricFourDim`
(`exists_smooth_or_cone`, see [PairedQuadricExclusion.md](PairedQuadricExclusion.md)). Since
`HodgePaired` is invariant under congruence of either side, this normalization costs nothing in
the case analysis.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
