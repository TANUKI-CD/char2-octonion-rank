import OctonionRank.LowerBound.PairedQuadricConeNodes

/-! The node data of a side whose polar parts are of cone type. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- Cone coordinates `(M₀₁, M₀₂, M₀₃, M₁₂)` of a matrix. -/
def coneCoords (M : Matrix (Fin 4) (Fin 4) F) : Fin 4 → F := ![M 0 1, M 0 2, M 0 3, M 1 2]

/-- The alternating matrix of cone type with given coordinates. -/
def embedCone : (Fin 4 → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun w := !![0, w 0, w 1, w 2; w 0, 0, w 3, w 1; w 1, w 3, 0, 0; w 2, w 1, 0, 0]
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem embedCone_coneCoords {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (hc : ConePolar M) : embedCone (coneCoords M) = M := by
  obtain ⟨hd, hsym⟩ := hM
  have h10 := hsym 1 0; have h20 := hsym 2 0; have h30 := hsym 3 0; have h21 := hsym 2 1
  have h31 := hsym 3 1; have h32 := hsym 3 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedCone, coneCoords, hd, hc.1, hc.2, h10, h20, h30, h21,
    h31, h32]
  all_goals first | rfl | rw [hc.2] | rw [← hc.1, hsym]

/-- The full diagonal. -/
def diag4 : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 4 → F) where
  toFun D := ![D 0 0, D 1 1, D 2 2, D 3 3]
  map_add' D E := by funext k; fin_cases k <;> simp
  map_smul' c D := by funext k; fin_cases k <;> simp

theorem diag4_alt (M : Matrix (Fin 4) (Fin 4) F) (hM : IsAltMatrix M) : diag4 M = 0 := by
  funext k; fin_cases k <;> simp [diag4, hM.1]

namespace RegularSide

variable (s : RegularSide F)

/-- Hypotheses of a side in cone normal form. -/
structure ConeSide [CharP F 2] : Prop where
  ind : LinearIndependent F s.dyad
  hx : ∀ t, s.x t ≠ 0
  hy : ∀ t, s.y t ≠ 0
  four : finrank F s.polarSpan = 4
  cone : ∀ t, ConePolar (polarPart (s.dyad t))

variable {s}

theorem ConeSide.exists_L [CharP F 2] (h : s.ConeSide) :
    ∃ L : (Fin 4 → F) →ₗ[F] (Fin 4 → F),
      ∀ t, L (coneCoords (polarPart (s.dyad t))) = diag4 (s.dyad t) := by
  obtain ⟨g, hg⟩ := s.factor_cross s (fun _ => rfl) h.ind h.four diag4 diag4_alt
  refine ⟨g.comp embedCone, fun t => ?_⟩
  rw [LinearMap.comp_apply, embedCone_coneCoords (polar_isAlt s t) (h.cone t), ← hg t]

/-- The node data of a cone side. -/
noncomputable def ConeSide.nodes [CharP F 2] (h : s.ConeSide) : ConeNodes F where
  w t := coneCoords (polarPart (s.dyad t))
  L := h.exists_L.choose
  pf t := by
    have hpf : altPf (polarPart (s.dyad t)) = 0 := altPf_polarPart_dyad (s.x t) (s.y t)
    have h23 := (h.cone t).1; have hb := (h.cone t).2
    unfold altPf at hpf
    rw [h23, mul_zero, zero_add, ← hb] at hpf
    simp only [coneCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
    linear_combination (norm := char2_ring) hpf
  indep S hS c hc := by
    classical
    let c' : Fin 10 → F := fun t => if t ∈ S then c t else 0
    have hpol : polarPart (s.combSig c') = 0 := by
      have e : polarPart (s.combSig c') =
          embedCone (∑ t ∈ S, c t • coneCoords (polarPart (s.dyad t))) := by
        simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => by simp [c', ht])]
        apply Finset.sum_congr rfl
        intro t ht
        simp only [c', ht, if_true]
        rw [embedCone_coneCoords (polar_isAlt s t) (h.cone t)]
      rw [e, hc, map_zero]
    have halt := s.alt_of_polar_zero_four h.ind h.four (s.combSig_mem_dyadSpan c') hpol
    have hz := s.coeff_eq_zero_of_alt_four h.ind c' halt S hS (fun t ht => by simp [c', ht])
    intro t ht
    have := congrFun hz t
    simpa [c', ht] using this
  N1 t := by
    rw [h.exists_L.choose_spec t]
    have h23 := (h.cone t).1; have hb := (h.cone t).2
    simp only [polarPart_apply, dyad] at h23 hb
    simp [coneCoords, diag4, polarPart_apply, dyad]
    linear_combination (norm := char2_ring) (s.x t 2 * s.y t 0 + s.x t 1 * s.y t 3) * h23 +
      (s.x t 2 * s.y t 3) * hb
  N2 t := by
    rw [h.exists_L.choose_spec t]
    have hb := (h.cone t).2
    simp only [polarPart_apply, dyad] at hb
    simp [coneCoords, diag4, polarPart_apply, dyad]
    linear_combination (norm := char2_ring) (s.x t 0 * s.x t 2 * s.y t 0 ^ 2 +
      s.x t 1 * s.x t 3 * s.y t 0 ^ 2 + s.x t 0 ^ 2 * s.y t 0 * s.y t 2 +
      s.x t 0 ^ 2 * s.y t 1 * s.y t 3) * hb
  N3 t := by
    rw [h.exists_L.choose_spec t]
    simp [coneCoords, diag4, polarPart_apply, dyad]
    char2_ring
  vertex t hc hd := by
    rw [h.exists_L.choose_spec t]
    have hne := s.polarPart_ne_zero_of_four h.ind h.hx h.hy h.four t
    have h23 := (h.cone t).1; have hb := (h.cone t).2
    simp only [coneCoords, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero] at hc hd
    have hpf : altPf (polarPart (s.dyad t)) = 0 := altPf_polarPart_dyad (s.x t) (s.y t)
    unfold altPf at hpf
    rw [h23, mul_zero, zero_add, ← hb, hc, zero_mul, add_zero] at hpf
    have h02 : polarPart (s.dyad t) 0 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by rw [sq]; exact hpf)
    have h13 : polarPart (s.dyad t) 1 3 = 0 := by rw [← hb]; exact h02
    have ha : polarPart (s.dyad t) 0 1 ≠ 0 := by
      intro ha
      apply hne
      have hd' := (polar_isAlt s t)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd'.1] <;>
        first | assumption | (rw [hd'.2]; assumption) | skip
    simp only [polarPart_apply, dyad] at h02 h13 hc hd h23 ha
    simp only [diag4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, dyad]
    have hx2 : (s.x t 0 * s.y t 1 + s.x t 1 * s.y t 0) * s.x t 2 = 0 := by
      linear_combination (norm := char2_ring) s.x t 1 * h02 + s.x t 0 * hd
    have hx3 : (s.x t 0 * s.y t 1 + s.x t 1 * s.y t 0) * s.x t 3 = 0 := by
      linear_combination (norm := char2_ring) s.x t 1 * hc + s.x t 0 * h13
    rw [(mul_eq_zero.mp hx2).resolve_left ha, (mul_eq_zero.mp hx3).resolve_left ha]
    simp
  nondeg lam hlam := by
    obtain ⟨t, ht⟩ := s.exists_functional_dyad_ne_zero
      (entryLin 2 3 + lam • (entryLin 0 2 + entryLin 2 0))
      (polarPart_dyadMatrix_isAlt (Pi.single 2 1 : Vec 4 F) (Pi.single 3 1))
      (by simp [entryLin_apply, polarPart_dyadMatrix])
    apply ht
    have hL := hlam (coneCoords (polarPart (s.dyad t)))
    rw [h.exists_L.choose_spec t] at hL
    have h23 := (h.cone t).1
    have hpf : altPf (polarPart (s.dyad t)) = 0 := altPf_polarPart_dyad (s.x t) (s.y t)
    have hb := (h.cone t).2
    unfold altPf at hpf
    rw [h23, mul_zero, zero_add, ← hb] at hpf
    simp only [diag4, coneCoords, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hL
    obtain ⟨e2, e3⟩ := hL
    simp only [polarPart_apply, dyad] at h23 hpf e2 e3
    simp only [LinearMap.add_apply, LinearMap.smul_apply, entryLin_apply, smul_eq_mul, dyad]
    have hsq : (s.x t 2 * s.y t 3 + lam * (s.x t 0 * s.y t 2 + s.x t 2 * s.y t 0)) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) s.x t 2 * s.y t 3 * h23 + s.x t 3 * s.y t 3 * e2 +
        lam * (s.x t 1 * s.y t 2 + s.x t 2 * s.y t 1) * e3 + lam ^ 2 * hpf
    exact pow_eq_zero_iff (by norm_num) |>.mp hsq

end RegularSide

end OctonionRank
