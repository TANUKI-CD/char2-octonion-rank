import OctonionRank.LowerBound.PairedQuadricSmoothSide

/-! Construction of the abstract node data of a smooth side. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

variable (s : RegularSide F)

/-- Hypotheses of a side in smooth normal form. -/
structure SmoothSide [CharP F 2] : Prop where
  ind : LinearIndependent F s.dyad
  hx : ∀ t, s.x t ≠ 0
  hy : ∀ t, s.y t ≠ 0
  four : finrank F s.polarSpan = 4
  smooth : ∀ t, SmoothPolar (polarPart (s.dyad t))

theorem polar_isAlt [CharP F 2] (s : RegularSide F) (t : Fin 10) :
    IsAltMatrix (polarPart (s.dyad t)) := polarPart_dyadMatrix_isAlt _ _

variable {s}

theorem SmoothSide.exists_LP [CharP F 2] (h : s.SmoothSide) :
    ∃ L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F),
      ∀ t, L (blockU (polarPart (s.dyad t))) = ![s.dyad t 0 0, s.dyad t 1 1] := by
  obtain ⟨g, hg⟩ := s.factor_cross s (fun _ => rfl) h.ind h.four (diagPair 0 1) (diagPair_alt 0 1)
  refine ⟨g.comp embedSmooth, fun t => ?_⟩
  rw [LinearMap.comp_apply, embedSmooth_blockU (polar_isAlt s t) (h.smooth t),
    ← hg t]
  rfl

theorem SmoothSide.exists_LQ [CharP F 2] (h : s.SmoothSide) :
    ∃ L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F),
      ∀ t, L (blockU (polarPart (s.dyad t))) = ![s.dyad t 2 2, s.dyad t 3 3] := by
  obtain ⟨g, hg⟩ := s.factor_cross s (fun _ => rfl) h.ind h.four (diagPair 2 3) (diagPair_alt 2 3)
  refine ⟨g.comp embedSmooth, fun t => ?_⟩
  rw [LinearMap.comp_apply, embedSmooth_blockU (polar_isAlt s t) (h.smooth t),
    ← hg t]
  rfl

/-- The node data of a smooth side. -/
noncomputable def SmoothSide.nodes [CharP F 2] (h : s.SmoothSide) : SmoothNodes F where
  u t := blockU (polarPart (s.dyad t))
  LP := h.exists_LP.choose
  LQ := h.exists_LQ.choose
  det_zero t := by
    have hpf : altPf (polarPart (s.dyad t)) = 0 := altPf_polarPart_dyad (s.x t) (s.y t)
    have h01 := (h.smooth t).1
    rw [Matrix.det_fin_two]
    change polarPart (s.dyad t) 0 2 * polarPart (s.dyad t) 1 3 -
      polarPart (s.dyad t) 0 3 * polarPart (s.dyad t) 1 2 = 0
    unfold altPf at hpf
    rw [h01, zero_mul, zero_add] at hpf
    linear_combination (norm := char2_ring) hpf
  indep S hS c hc := by
    classical
    let c' : Fin 10 → F := fun t => if t ∈ S then c t else 0
    have hpol : polarPart (s.combSig c') = 0 := by
      have e : polarPart (s.combSig c') = embedSmooth (∑ t ∈ S, c t • blockU (polarPart (s.dyad t))) := by
        simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => by simp [c', ht])]
        apply Finset.sum_congr rfl
        intro t ht
        simp only [c', ht, if_true]
        rw [embedSmooth_blockU (polar_isAlt s t) (h.smooth t)]
      rw [e, hc, map_zero]
    have halt := s.alt_of_polar_zero_four h.ind h.four (s.combSig_mem_dyadSpan c') hpol
    have hz := s.coeff_eq_zero_of_alt_four h.ind c' halt S hS (fun t ht => by simp [c', ht])
    intro t ht
    have := congrFun hz t
    simpa [c', ht] using this
  splitP t v hv := by
    rw [h.exists_LP.choose_spec t]
    simpa [dyad] using s.smooth_splitP h.ind h.hx h.hy h.four t (h.smooth t) v hv
  splitQ t w hw := by
    rw [h.exists_LQ.choose_spec t]
    simpa [dyad] using s.smooth_splitQ h.ind h.hx h.hy h.four t (h.smooth t) w hw
  LP_ne hL := by
    have hz : ∀ t, s.dyad t 0 0 = 0 ∧ s.dyad t 1 1 = 0 := by
      intro t
      have := h.exists_LP.choose_spec t
      rw [hL, LinearMap.zero_apply] at this
      exact ⟨(congrFun this 0).symm, (congrFun this 1).symm⟩
    obtain ⟨t, ht⟩ := s.exists_functional_dyad_ne_zero (entryLin 0 1)
      (polarPart_dyadMatrix_isAlt (Pi.single 0 1 : Vec 4 F) (Pi.single 1 1))
      (by rw [entryLin_apply, polarPart_dyadMatrix]; simp)
    apply ht
    have h01 : s.x t 0 * s.y t 1 + s.x t 1 * s.y t 0 = 0 := (h.smooth t).1
    have h0 := (hz t).1; have h1 := (hz t).2
    simp only [dyad] at h0 h1
    simp only [entryLin, LinearMap.coe_mk, AddHom.coe_mk, dyad]
    have : (s.x t 0 * s.y t 1) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) s.x t 0 * s.y t 1 * h01 + s.x t 1 * s.y t 1 * h0
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  LQ_ne hL := by
    have hz : ∀ t, s.dyad t 2 2 = 0 ∧ s.dyad t 3 3 = 0 := by
      intro t
      have := h.exists_LQ.choose_spec t
      rw [hL, LinearMap.zero_apply] at this
      exact ⟨(congrFun this 0).symm, (congrFun this 1).symm⟩
    obtain ⟨t, ht⟩ := s.exists_functional_dyad_ne_zero (entryLin 2 3)
      (polarPart_dyadMatrix_isAlt (Pi.single 2 1 : Vec 4 F) (Pi.single 3 1))
      (by rw [entryLin_apply, polarPart_dyadMatrix]; simp)
    apply ht
    have h23 : s.x t 2 * s.y t 3 + s.x t 3 * s.y t 2 = 0 := (h.smooth t).2
    have h0 := (hz t).1; have h1 := (hz t).2
    simp only [dyad] at h0 h1
    simp only [entryLin, LinearMap.coe_mk, AddHom.coe_mk, dyad]
    have : (s.x t 2 * s.y t 3) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) s.x t 2 * s.y t 3 * h23 + s.x t 3 * s.y t 3 * h0
    exact pow_eq_zero_iff (by norm_num) |>.mp this

end RegularSide

end OctonionRank
