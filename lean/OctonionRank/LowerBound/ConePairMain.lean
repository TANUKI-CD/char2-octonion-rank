import OctonionRank.LowerBound.ConePairAlign

/-! Two Hodge-paired sides whose polar spans are both four-dimensional cones do not exist
(`cone_polar_pair_exclusion`). After a ruling chart on the first side and a cone-preserving
congruence of the second side aligning the node coordinates, the contradiction is
`cone_cone_aligned_false`. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

/-- Cone coordinates as a linear map. -/
def coneLin : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 4 → F) where
  toFun := coneCoords
  map_add' M N := by funext i; fin_cases i <;> simp [coneCoords]
  map_smul' c M := by funext i; fin_cases i <;> simp [coneCoords]

namespace RegularSide

variable {s₁ s₂ : RegularSide F}

/-- The cone coordinates of the second side are a linear isomorphic image of those of the
first. -/
theorem exists_node_map [CharP F 2] (hp : HodgePaired s₁ s₂) (h₁ : s₁.ConeSide)
    (h₂ : s₂.ConeSide) :
    ∃ Pm : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F), ∀ t, h₂.nodes.w t = Pm (h₁.nodes.w t) := by
  obtain ⟨g', hg'⟩ := s₁.factor_cross s₂ hp.1 h₁.ind h₁.four (coneLin.comp polarPart)
    (fun M hM => by rw [LinearMap.comp_apply, polarPart_alt hM, map_zero])
  set P := g'.comp embedCone with hPdef
  have hP : ∀ t, h₂.nodes.w t = P (h₁.nodes.w t) := by
    intro t
    have := hg' t
    rw [LinearMap.comp_apply, ← embedCone_coneCoords (polar_isAlt s₁ t) (h₁.cone t)] at this
    exact this
  have hsurj : Function.Surjective P := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← h₂.nodes.span_w, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, (hP t).symm⟩
  have hinj : Function.Injective P := LinearMap.injective_iff_surjective.mpr hsurj
  exact ⟨LinearEquiv.ofBijective P ⟨hinj, hsurj⟩, hP⟩

/-- Two Hodge-paired sides whose polar parts are both of cone type do not exist. -/
theorem cone_cone_pair_false [CharP F 2] [IsAlgClosed F] (hp : HodgePaired s₁ s₂)
    (h₁ : s₁.ConeSide) (h₂ : s₂.ConeSide) : False := by
  classical
  obtain ⟨γ, hα3, hc, hinj, -, hAB, -⟩ := h₁.nodes.exists_chart_graph
  -- a ruling chart on the first side
  have hZ₁ : IsUnit (chartZ γ : Matrix (Fin 4) (Fin 4) F) := chartZ_isUnit γ
  have h₁' : (s₁.congr (chartZ γ) hZ₁).ConeSide := h₁.congr_cone hZ₁
  have hN₁ : h₁'.nodes = h₁.nodes.transform γ := h₁.chart_nodes γ h₁'
  have hp₁ : HodgePaired (s₁.congr (chartZ γ) hZ₁) s₂ := hp.congr_left (chartZ γ) hZ₁
  rw [← hN₁] at hα3 hc hinj hAB
  -- the node map is a similitude of the cone
  obtain ⟨Pm, hPm⟩ := exists_node_map hp₁ h₁' h₂
  obtain ⟨l, hl, hsim⟩ := h₁'.nodes.similitude h₂.nodes hα3 hc hinj hAB Pm hPm
  have hsim' : ∀ u, conePf (Pm.symm u) = l⁻¹ * conePf u := by
    intro u
    have := hsim (Pm.symm u)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  -- align the second side
  obtain ⟨p, q, r, s, ν, e00, e01, e10, e11, hν, hΔ, hmap⟩ :=
    exists_coneZ_of_similitude Pm.symm l⁻¹ (inv_ne_zero hl) hsim'
  have hZ₂ : IsUnit (coneZ p q r s ν e00 e01 e10 e11) := coneZ_isUnit hν hΔ
  have h₂' : (s₂.congr (coneZ p q r s ν e00 e01 e10 e11) hZ₂).ConeSide := h₂.congr_cone hZ₂
  have hp₂ := hp₁.congr_right (coneZ p q r s ν e00 e01 e10 e11) hZ₂
  have hw : ∀ t, h₂'.nodes.w t = h₁'.nodes.w t := by
    intro t
    rw [h₂.congr_cone_w hZ₂ h₂' t, ← hmap, hPm, LinearEquiv.symm_apply_apply]
  exact cone_cone_aligned_false hp₂ h₁' h₂' hw hα3 hc hinj hAB

end RegularSide

end OctonionRank
