import OctonionRank.LowerBound.PairedQuadricSmoothCFMain

/-! Abstract node data of a cone side. The polar parts of a side whose polar span is the cone
space `{M₂₃ = 0, M₀₂ = M₁₃}` have coordinates `w = (a,b,c,d) = (M₀₁, M₀₂, M₀₃, M₁₂)` with
`b² = cd`, and the diagonals of the dyads are a linear map `L` of `w`. The splitting conditions
of `regular_pencil_paired_quadrics` (section "The quadric cone") become the polynomial identities
`N1, N2, N3` below. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- Abstract node data of a cone side. -/
structure ConeNodes (F : Type*) [Field F] where
  w : Fin 10 → (Fin 4 → F)
  L : (Fin 4 → F) →ₗ[F] (Fin 4 → F)
  pf : ∀ t, w t 1 ^ 2 = w t 2 * w t 3
  indep : ∀ S : Finset (Fin 10), S.card ≤ 4 → ∀ c : Fin 10 → F,
    ∑ t ∈ S, c t • w t = 0 → ∀ t ∈ S, c t = 0
  N1 : ∀ t, w t 2 * L (w t) 2 + w t 3 * L (w t) 3 = 0
  N2 : ∀ t, w t 2 ^ 2 * L (w t) 1 + w t 1 ^ 2 * L (w t) 0 + w t 0 ^ 2 * L (w t) 3 +
    w t 0 * w t 1 * w t 2 = 0
  N3 : ∀ t, w t 3 ^ 2 * L (w t) 0 + w t 1 ^ 2 * L (w t) 1 + w t 0 ^ 2 * L (w t) 2 +
    w t 0 * w t 1 * w t 3 = 0
  vertex : ∀ t, w t 2 = 0 → w t 3 = 0 → L (w t) 2 = 0 ∧ L (w t) 3 = 0
  nondeg : ∀ lam : F, ¬ ∀ u : Fin 4 → F, L u 2 = lam * u 3 ∧ L u 3 = lam * u 2

namespace ConeNodes

variable (N : ConeNodes F)

theorem w_ne (t : Fin 10) : N.w t ≠ 0 := by
  intro h
  have := N.indep {t} (by simp) (fun _ => 1) (by simp [h]) t (by simp)
  exact one_ne_zero this

/-- The change of ruling parameter. -/
def chartLin (γ : F) : (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun w := ![w 0, w 1 + γ * w 2, w 3 + γ ^ 2 * w 2, w 2]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by funext i; fin_cases i <;> simp <;> ring

/-- Its inverse. -/
def chartInv (γ : F) : (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun w := ![w 0, w 1 + γ * w 3, w 3, w 2 + γ ^ 2 * w 3]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by funext i; fin_cases i <;> simp <;> ring

theorem chartInv_chartLin [CharP F 2] (γ : F) (w : Fin 4 → F) : chartInv γ (chartLin γ w) = w := by
  funext i; fin_cases i <;> simp [chartInv, chartLin] <;> char2_ring

theorem chartLin_chartInv [CharP F 2] (γ : F) (w : Fin 4 → F) : chartLin γ (chartInv γ w) = w := by
  funext i; fin_cases i <;> simp [chartInv, chartLin] <;> char2_ring

/-- The transformed diagonal map. -/
def chartL (γ : F) (L : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) : (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun w' := ![γ ^ 2 * L (chartInv γ w') 0 + L (chartInv γ w') 1 + γ * (chartInv γ w') 0,
    L (chartInv γ w') 0, L (chartInv γ w') 3, L (chartInv γ w') 2 + γ ^ 2 * L (chartInv γ w') 3]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by funext i; fin_cases i <;> simp <;> ring

theorem chartL_apply [CharP F 2] (γ : F) (L : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) (w : Fin 4 → F) :
    chartL γ L (chartLin γ w) =
      ![γ ^ 2 * L w 0 + L w 1 + γ * w 0, L w 0, L w 3, L w 2 + γ ^ 2 * L w 3] := by
  simp only [chartL, LinearMap.coe_mk, AddHom.coe_mk, chartInv_chartLin]

theorem chartLin_apply (γ : F) (w : Fin 4 → F) :
    chartLin γ w = ![w 0, w 1 + γ * w 2, w 3 + γ ^ 2 * w 2, w 2] := rfl

/-- Change of the ruling parameter. -/
noncomputable def transform [CharP F 2] (γ : F) : ConeNodes F where
  w t := chartLin γ (N.w t)
  L := chartL γ N.L
  pf t := by
    have := N.pf t
    simp [chartLin]
    linear_combination (norm := char2_ring) this
  indep S hS c hc := by
    apply N.indep S hS c
    have := congrArg (chartInv γ) hc
    simpa [map_sum, map_smul, chartInv_chartLin] using this
  N1 t := by
    have := N.N1 t
    rw [chartL_apply, chartLin_apply]
    simp
    linear_combination (norm := char2_ring) this
  N2 t := by
    have h2 := N.N2 t; have h3 := N.N3 t; have hp := N.pf t
    rw [chartL_apply, chartLin_apply]
    simp
    linear_combination (norm := char2_ring) γ * N.w t 0 * hp + h3 + γ ^ 2 * h2
  N3 t := by
    have h2 := N.N2 t; have hp := N.pf t
    rw [chartL_apply, chartLin_apply]
    simp
    linear_combination (norm := char2_ring) h2
  vertex t h2 h3 := by
    simp [chartLin] at h2 h3
    have hc : N.w t 2 = 0 := h3
    have hd : N.w t 3 = 0 := by rw [hc, mul_zero, add_zero] at h2; exact h2
    obtain ⟨v2, v3⟩ := N.vertex t hc hd
    rw [chartL_apply]
    simp [v2, v3]
  nondeg lam h := by
    apply N.nondeg lam
    intro u
    have h' := h (chartLin γ u)
    rw [chartL_apply, chartLin_apply] at h'
    simp at h'
    obtain ⟨e1, e2⟩ := h'
    refine ⟨?_, e1⟩
    rw [e1] at e2
    linear_combination (norm := char2_ring) e2

end ConeNodes

end OctonionRank
