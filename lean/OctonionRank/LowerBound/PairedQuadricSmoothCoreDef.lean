import OctonionRank.LowerBound.PairedQuadricSmoothPairHodge

/-! The data of two Hodge-paired smooth sides after normalization (`smooth_polar_pair_exclusion`,
section "Orientation equations on the ten nodes"). The common nodes `u t = p ⊗ q`, the cross
coefficients `r t, r' t` of the two dyads, the action `X ↦ G Xᵀ H` of the pairing on mixed blocks
(it exchanges the rulings), the linear map `D` of the orientation equation, the rank-one
relations, and the spread condition saying that the mixed blocks of alternating matrices
`Σ c_t r_t u_t` (with `Σ c_t u_t = 0`) cover all `2 × 2` matrices. -/

namespace OctonionRank

open Module Matrix

/-- Normalized data of a pair of Hodge-paired smooth sides. -/
structure SmoothPairCore (F : Type*) [Field F] where
  N : SmoothNodes F
  G : Matrix (Fin 2) (Fin 2) F
  H : Matrix (Fin 2) (Fin 2) F
  hG : IsUnit G
  hH : IsUnit H
  D : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F
  r : Fin 10 → F
  r' : Fin 10 → F
  eigen : ∀ t, D (N.u t) = r' t • N.u t + r t • (G * (N.u t)ᵀ * H)
  rk1 : ∀ t (i j : Fin 2), N.LP (N.u t) i * N.LQ (N.u t) j = (r t ^ 2 + r t) * N.u t i j ^ 2
  rk2 : ∀ t, r' t ^ 2 + r' t = G.det * H.det * (r t ^ 2 + r t)
  spread : ∀ X : Matrix (Fin 2) (Fin 2) F, ∃ c : Fin 10 → F,
    ∑ t, c t • N.u t = 0 ∧ ∑ t, (c t * r t) • N.u t = X

end OctonionRank
