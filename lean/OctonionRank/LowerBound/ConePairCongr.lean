import OctonionRank.LowerBound.ConePairAligned

/-! Congruences preserving the cone normal form. A matrix
`Z = [[P, E], [0, ν adj(P)ᵀ]]` (in `2 × 2` blocks, `P = [[p, q], [r, s]]`) maps the cone space
`{M₂₃ = 0, M₀₂ = M₁₃}` to itself, and acts on cone coordinates by an explicit linear map. The
ruling-chart change of `ConeNodes.transform` is one of them. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

/-- A congruence matrix preserving the cone space. -/
def coneZ (p q r s ν e00 e01 e10 e11 : F) : Matrix (Fin 4) (Fin 4) F :=
  !![p, q, e00, e01; r, s, e10, e11; 0, 0, ν * s, ν * r; 0, 0, ν * q, ν * p]

/-- Its action on cone coordinates. -/
def coneMap (p q r s ν e00 e01 e10 e11 : F) : (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun w := ![(q * r + p * s) * w 0 + (r * e00 + s * e01 + p * e10 + q * e11) * w 1 +
      (r * e01 + p * e11) * w 2 + (s * e00 + q * e10) * w 3,
    ν * ((q * r + p * s) * w 1 + p * r * w 2 + q * s * w 3),
    ν * (p ^ 2 * w 2 + q ^ 2 * w 3), ν * (r ^ 2 * w 2 + s ^ 2 * w 3)]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by funext i; fin_cases i <;> simp <;> ring

theorem coneZ_embedCone [CharP F 2] (p q r s ν e00 e01 e10 e11 : F) (w : Fin 4 → F) :
    coneZ p q r s ν e00 e01 e10 e11 * embedCone w * (coneZ p q r s ν e00 e01 e10 e11)ᵀ =
      embedCone (coneMap p q r s ν e00 e01 e10 e11 w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coneZ, coneMap, embedCone, Matrix.mul_apply, Fin.sum_univ_four] <;> char2_ring

theorem coneZ_det [CharP F 2] (p q r s ν e00 e01 e10 e11 : F) :
    (coneZ p q r s ν e00 e01 e10 e11).det = (ν * (q * r + p * s)) ^ 2 := by
  rw [det_four_explicit]
  simp [coneZ]
  char2_ring

theorem coneZ_isUnit [CharP F 2] {p q r s ν e00 e01 e10 e11 : F} (hν : ν ≠ 0)
    (hΔ : q * r + p * s ≠ 0) : IsUnit (coneZ p q r s ν e00 e01 e10 e11) := by
  rw [Matrix.isUnit_iff_isUnit_det, coneZ_det]
  exact (pow_ne_zero 2 (mul_ne_zero hν hΔ)).isUnit

theorem coneCoords_embedCone (w : Fin 4 → F) : coneCoords (embedCone w) = w := by
  funext i; fin_cases i <;> simp [coneCoords, embedCone]

theorem embedCone_conePolar (w : Fin 4 → F) : ConePolar (embedCone w) := by
  constructor <;> simp [embedCone]

namespace ConeNodes

theorem span_w (N : ConeNodes F) : Submodule.span F (Set.range N.w) = ⊤ := by
  classical
  have h410 : 4 ≤ 10 := by norm_num
  set f : Fin 4 → (Fin 4 → F) := fun i => N.w (Fin.castLE h410 i) with hf
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let S : Finset (Fin 10) := Finset.univ.image (Fin.castLE h410)
    let c : Fin 10 → F := fun t => if h : t.val < 4 then g ⟨t.val, h⟩ else 0
    have hS : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
    have hsum : ∑ t ∈ S, c t • N.w t = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective _ h)]
      simpa [c, hf] using hg
    have := N.indep S hS c hsum (Fin.castLE h410 i) (Finset.mem_image_of_mem _ (by simp))
    simpa [c] using this
  have h4 : Fintype.card (Fin 4) = finrank F (Submodule.span F (Set.range f)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Fintype.card_fin] at h4
  have hle : Submodule.span F (Set.range f) ≤ Submodule.span F (Set.range N.w) := by
    apply Submodule.span_mono; rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have h5 := Submodule.finrank_mono hle
  have hM : finrank F (Fin 4 → F) = 4 := by simp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [hM]; omega

theorem ext_of {N N' : ConeNodes F} (hw : N.w = N'.w) (hL : N.L = N'.L) : N = N' := by
  cases N; cases N'; subst hw; subst hL; rfl

end ConeNodes

namespace RegularSide

variable {s : RegularSide F}

/-- A cone-preserving congruence keeps the cone normal form. -/
theorem ConeSide.congr_cone [CharP F 2] (h : s.ConeSide) {p q r s' ν e00 e01 e10 e11 : F}
    (hZ : IsUnit (coneZ p q r s' ν e00 e01 e10 e11)) :
    (s.congr (coneZ p q r s' ν e00 e01 e10 e11) hZ).ConeSide where
  ind := s.congr_linearIndependent_of _ hZ h.ind
  hx := s.congr_x_ne_zero _ hZ h.hx
  hy := s.congr_y_ne_zero _ hZ h.hy
  four := by rw [s.congr_polarSpan_finrank]; exact h.four
  cone t := by
    rw [s.congr_polarPart, ← embedCone_coneCoords (polar_isAlt s t) (h.cone t)]
    change ConePolar (coneZ p q r s' ν e00 e01 e10 e11 * embedCone _ *
      (coneZ p q r s' ν e00 e01 e10 e11)ᵀ)
    rw [coneZ_embedCone]
    exact embedCone_conePolar _

theorem ConeSide.congr_cone_w [CharP F 2] (h : s.ConeSide) {p q r s' ν e00 e01 e10 e11 : F}
    (hZ : IsUnit (coneZ p q r s' ν e00 e01 e10 e11))
    (h' : (s.congr (coneZ p q r s' ν e00 e01 e10 e11) hZ).ConeSide) (t : Fin 10) :
    h'.nodes.w t = coneMap p q r s' ν e00 e01 e10 e11 (h.nodes.w t) := by
  change coneCoords (polarPart ((s.congr _ hZ).dyad t)) = _
  rw [s.congr_polarPart, ← embedCone_coneCoords (polar_isAlt s t) (h.cone t)]
  change coneCoords (coneZ p q r s' ν e00 e01 e10 e11 * embedCone _ *
    (coneZ p q r s' ν e00 e01 e10 e11)ᵀ) = _
  rw [coneZ_embedCone, coneCoords_embedCone]
  rfl

/-- The chart congruence. -/
def chartZ (γ : F) : Matrix (Fin 4) (Fin 4) F := coneZ γ 1 1 0 1 0 0 0 0

theorem chartZ_isUnit [CharP F 2] (γ : F) : IsUnit (chartZ γ) :=
  coneZ_isUnit one_ne_zero (by simp)

theorem coneMap_chart [CharP F 2] (γ : F) (w : Fin 4 → F) :
    coneMap γ 1 1 0 1 0 0 0 0 w = ConeNodes.chartLin γ w := by
  funext i; fin_cases i <;> simp [coneMap, ConeNodes.chartLin]; ring

/-- The nodes of the chart congruence are the transformed nodes. -/
theorem ConeSide.chart_nodes [CharP F 2] (h : s.ConeSide) (γ : F)
    (h' : (s.congr (chartZ γ) (chartZ_isUnit γ)).ConeSide) :
    h'.nodes = h.nodes.transform γ := by
  have hw : ∀ t, h'.nodes.w t = ConeNodes.chartLin γ (h.nodes.w t) := fun t => by
    rw [← coneMap_chart]; exact h.congr_cone_w (chartZ_isUnit γ) h' t
  apply ConeNodes.ext_of (funext hw)
  apply LinearMap.ext_on_range h'.nodes.span_w
  intro t
  funext j
  rw [← h'.diag_eq t j]
  show _ = ConeNodes.chartL γ h.nodes.L (h'.nodes.w t) j
  rw [hw t, ConeNodes.chartL_apply, s.congr_dyad]
  have h23 := (h.cone t).1
  simp only [polarPart_apply] at h23
  have hw0 : h.nodes.w t 0 = s.dyad t 0 1 + s.dyad t 1 0 := rfl
  rw [hw0]
  simp only [← h.diag_eq]
  fin_cases j <;> simp [chartZ, coneZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (norm := char2_ring) γ * h23

end RegularSide

end OctonionRank
