import OctonionRank.LowerBound.FiveCircuitFinalMaps

/-! The Schur hypotheses for the second compression at the radical input, and the
dimensions of its spaces. -/

namespace OctonionRank

open Module Polynomial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- Cutting a subspace by a linear functional nonzero on it lowers the dimension by one. -/
theorem finrank_inf_functional_ker (V : Submodule F (Vec 8 F)) (f : Vec 8 F →ₗ[F] F)
    (h : ∃ r ∈ V, f r ≠ 0) : finrank F ↥(V ⊓ LinearMap.ker f) + 1 = finrank F V := by
  obtain ⟨r, hr, hne⟩ := h
  let g := f.domRestrict V
  have hg : Function.Surjective g := fun c =>
    ⟨(c / f r) • ⟨r, hr⟩, by
      change f ((c / f r) • r) = c
      rw [map_smul]; change c / f r * f r = c; field_simp⟩
  have h1 := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_self] at h1
  have hk : LinearMap.ker g = (V ⊓ LinearMap.ker f).comap V.subtype := by
    ext w; simp [g, LinearMap.mem_ker]
  rw [hk, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
  omega

variable [CharP F 2] [IsAlgClosed F]

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

theorem xW (ff : FiveFinal sp x i j k) : x ∈ labelKernel d.a E := sp.fr.radical_le ff.hxR

theorem xH (ff : FiveFinal sp x i j k) : x ∈ ff.H := ⟨ff.xW, ff.hix⟩

theorem x0 (ff : FiveFinal sp x i j k) : zornNorm x = 0 := sp.sing x ff.hxR

theorem det0_ne (ff : FiveFinal sp x i j k) : ff.det2 x ≠ 0 := by
  have hl : conjForm (d.b e₁) (d.c e₂) x = 0 := ff.hlam x ff.hxR
  unfold det2 minorDet
  rw [hl, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero ff.hμ ff.hτ

theorem norm_det_expand (ff : FiveFinal sp x i j k) (w : Vec 8 F) (hw : w ∈ labelKernel d.a E)
    (s : F) :
    zornNorm (x + s • w) * ff.det2 (x + s • w) =
      s ^ 2 * (zornNorm w * ff.det2 x) +
        s ^ 3 * (zornNorm w * (minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) w x +
          minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w)) +
        s ^ 4 * (zornNorm w * ff.det2 w) := by
  unfold det2
  rw [minorDet_expand, zornNorm_add, zornNorm_smul, ff.x0, zornPolar_smul_right,
    sp.fr.rad x ff.hxR w hw]
  ring

theorem slice_at_x (ff : FiveFinal sp x i j k) (t : Vec 8 F) :
    ff.proj2 (zorn x t) = zorn x t := by
  rw [proj2_apply, sp.z_kills_radical_products ff.hxR t]
  have hφ : ff.phiL (zorn x t) = 0 := by
    rw [phiL_apply, zorn_conjugate_left, ff.x0, zero_smul]
    simp [dot]
  rw [hφ]
  simp

/-- The forward Taylor coefficients. -/
theorem hFwd (ff : FiveFinal sp x i j k) (w : ff.H) (t : ff.Z2) :
    (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 (ff.adjMap2 x t))) : Vec 8 F) = 0 ∧
    (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 (ff.adjLinMap2 w t))) : Vec 8 F) +
      (ff.outMap2 (termDiagonal (ff.wts2 w) (ff.inMap2 (ff.adjMap2 x t))) : Vec 8 F) = 0 ∧
    (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 (ff.adjQuadMap2 w t))) : Vec 8 F) +
      (ff.outMap2 (termDiagonal (ff.wts2 w) (ff.inMap2 (ff.adjLinMap2 w t))) : Vec 8 F) =
        (zornNorm (w : Vec 8 F) * ff.det2 x) • (t : Vec 8 F) := by
  set C := ff.outMap2
  set B := ff.inMap2
  set a := ff.wts2 x
  have hwW : (w : Vec 8 F) ∈ labelKernel d.a E := w.2.1
  set D' := minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) w x +
    minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w
  have key : ∀ s : F,
      (C (termDiagonal a (B (ff.adjMap2 x t))) : Vec 8 F) +
      s • ((C (termDiagonal a (B (ff.adjLinMap2 w t))) : Vec 8 F) +
        (C (termDiagonal (ff.wts2 w) (B (ff.adjMap2 x t))) : Vec 8 F)) +
      s ^ 2 • ((C (termDiagonal a (B (ff.adjQuadMap2 w t))) : Vec 8 F) +
        (C (termDiagonal (ff.wts2 w) (B (ff.adjLinMap2 w t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * ff.det2 x) • (t : Vec 8 F)) +
      s ^ 3 • ((C (termDiagonal a (B (ff.adjMap2 w t))) : Vec 8 F) +
        (C (termDiagonal (ff.wts2 w) (B (ff.adjQuadMap2 w t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * D') • (t : Vec 8 F)) +
      s ^ 4 • ((C (termDiagonal (ff.wts2 w) (B (ff.adjMap2 w t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * ff.det2 w) • (t : Vec 8 F)) = 0 := by
    intro s
    have hy : x + s • (w : Vec 8 F) ∈ ff.H := ff.H.add_mem ff.xH (ff.H.smul_mem s w.2)
    have e := ff.slice2 hy (ff.adjMap2 (x + s • (w : Vec 8 F)) t)
    rw [ff.adjMap2_apply, ff.slice_adj2 _ _ t.2, ff.norm_det_expand w hwW s, ff.wts2_add_smul,
      ff.adjMap2_expand w s, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, slice_expand4] at e
    simp only [Submodule.coe_add, Submodule.coe_smul] at e
    rw [← sub_eq_zero] at e
    rw [← e]
    module
  obtain ⟨c0, c1, c2, _, _⟩ := quartic_vector_coeffs_zero _ _ _ _ _ key
  exact ⟨c0, c1, sub_eq_zero.mp c2⟩

/-- The backward Taylor coefficients. -/
theorem hBwd (ff : FiveFinal sp x i j k) (w : ff.H) (t : ff.Y2) :
    (ff.adjMap2 x (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 t))) : Vec 8 F) = 0 ∧
    (ff.adjLinMap2 w (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 t))) : Vec 8 F) +
      (ff.adjMap2 x (ff.outMap2 (termDiagonal (ff.wts2 w) (ff.inMap2 t))) : Vec 8 F) = 0 ∧
    (ff.adjQuadMap2 w (ff.outMap2 (termDiagonal (ff.wts2 x) (ff.inMap2 t))) : Vec 8 F) +
      (ff.adjLinMap2 w (ff.outMap2 (termDiagonal (ff.wts2 w) (ff.inMap2 t))) : Vec 8 F) =
        (zornNorm (w : Vec 8 F) * ff.det2 x) • (t : Vec 8 F) := by
  set C := ff.outMap2
  set B := ff.inMap2
  set a := ff.wts2 x
  have hwW : (w : Vec 8 F) ∈ labelKernel d.a E := w.2.1
  set D' := minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) w x +
    minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w
  have key : ∀ s : F,
      (ff.adjMap2 x (C (termDiagonal a (B t))) : Vec 8 F) +
      s • ((ff.adjLinMap2 w (C (termDiagonal a (B t))) : Vec 8 F) +
        (ff.adjMap2 x (C (termDiagonal (ff.wts2 w) (B t))) : Vec 8 F)) +
      s ^ 2 • ((ff.adjQuadMap2 w (C (termDiagonal a (B t))) : Vec 8 F) +
        (ff.adjLinMap2 w (C (termDiagonal (ff.wts2 w) (B t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * ff.det2 x) • (t : Vec 8 F)) +
      s ^ 3 • ((ff.adjMap2 w (C (termDiagonal a (B t))) : Vec 8 F) +
        (ff.adjQuadMap2 w (C (termDiagonal (ff.wts2 w) (B t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * D') • (t : Vec 8 F)) +
      s ^ 4 • ((ff.adjMap2 w (C (termDiagonal (ff.wts2 w) (B t))) : Vec 8 F) -
        (zornNorm (w : Vec 8 F) * ff.det2 w) • (t : Vec 8 F)) = 0 := by
    intro s
    have hy : x + s • (w : Vec 8 F) ∈ ff.H := ff.H.add_mem ff.xH (ff.H.smul_mem s w.2)
    have e : (ff.adjMap2 (x + s • (w : Vec 8 F))
        (C (termDiagonal (ff.wts2 (x + s • (w : Vec 8 F))) (B t))) : Vec 8 F) =
        (zornNorm (x + s • (w : Vec 8 F)) * ff.det2 (x + s • (w : Vec 8 F))) • (t : Vec 8 F) := by
      rw [ff.adjMap2_apply, ff.slice2 hy]
      exact ff.adj_slice2 _ _ t.2
    rw [ff.norm_det_expand w hwW s, ff.wts2_add_smul, ff.adjMap2_expand w s, adj_expand4] at e
    simp only [Submodule.coe_add, Submodule.coe_smul] at e
    rw [← sub_eq_zero] at e
    rw [← e]
    module
  obtain ⟨c0, c1, c2, _, _⟩ := quartic_vector_coeffs_zero _ _ _ _ _ key
  exact ⟨c0, c1, sub_eq_zero.mp c2⟩

end FiveFinal

end OctonionRank
