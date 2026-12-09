import OctonionRank.LowerBound.FiveCircuitFinalHyps

/-! **No five-circuit, final step.** The second compression contradicts the polarized
Schur inequality: its adjugate coefficient at the radical input has rank two, the compressed
slice has rank four, and at most one of the eight labels is inactive at the input. -/

namespace OctonionRank

open Module Polynomial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

theorem u0_U (ff : FiveFinal sp x i j k) : zorn (zornConjugate x) (d.c e₂) ∈ sp.U :=
  ff.hlam x ff.hxR

theorem range_Lx_le_Z2 (ff : FiveFinal sp x i j k) : LinearMap.range (zornLeft x) ≤ ff.Z2 := by
  rintro _ ⟨t, rfl⟩
  refine Submodule.mem_inf.mpr ⟨(sp.mem_V _).mpr (sp.z_kills_radical_products ff.hxR t), ?_⟩
  change ff.phiL (zorn x t) = 0
  rw [phiL_apply, zorn_conjugate_left, ff.x0, zero_smul]
  simp [dot]

/-- The kernel of the adjugate at the radical input is the image of `L_x`. -/
theorem adj2_kernel (ff : FiveFinal sp x i j k) (t : Vec 8 F) (ht : t ∈ ff.Z2) :
    ff.adj2 x t = 0 ↔ t ∈ LinearMap.range (zornLeft x) := by
  have hl : conjForm (d.b e₁) (d.c e₂) x = 0 := ff.hlam x ff.hxR
  have hqt : conjForm (d.b e₁) t x = 0 := ht.2
  have hxc : zornConjugate x ≠ 0 := zornConjugate_ne_zero' ff.hx
  have hxc0 : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, ff.x0]
  have hK : LinearMap.ker (zornLeft (zornConjugate x)) = LinearMap.range (zornLeft x) := by
    have := zornLeft_ker_eq_range_conjugate hxc hxc0
    rwa [zornConjugate_involutive] at this
  set μ := conjForm (d.b e₁) (d.c k) x
  set τ := conjForm (d.b j) (d.c e₂) x
  set bt := conjForm (d.b j) t x
  have hform : ff.adj2 x t = μ • (bt • zorn (zornConjugate x) (d.c e₂) -
      τ • zorn (zornConjugate x) t) := by
    unfold adj2 adjTri
    rw [hl, hqt]
    funext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hμ : μ ≠ 0 := ff.hμ
  have hτ : τ ≠ 0 := ff.hτ
  rw [hform, smul_eq_zero, or_iff_right hμ]
  constructor
  · intro h0
    have h1 : zorn (zornConjugate x) (τ • t - bt • d.c e₂) = 0 := by
      change zornLeft (zornConjugate x) _ = 0
      rw [map_sub, map_smul, map_smul]
      change τ • zorn (zornConjugate x) t - bt • zorn (zornConjugate x) (d.c e₂) = 0
      rw [← neg_sub, h0, neg_zero]
    have hmem : τ • t - bt • d.c e₂ ∈ LinearMap.range (zornLeft x) := by rw [← hK]; exact h1
    have hz := (sp.mem_V _).mp (ff.range_Lx_le_Z2 hmem).1
    rw [FiveSparse.dot_sub_smul_left, (sp.mem_V t).mp ht.1, sp.hz2] at hz
    have hbt : bt = 0 := by simpa using hz
    rw [hbt, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero, or_iff_right hτ] at h0
    rw [← hK]; exact h0
  · rintro ⟨t', rfl⟩
    have hb : bt = 0 := by
      change dot (d.b j) (zorn (zornConjugate x) (zorn x t')) = 0
      rw [zorn_conjugate_left, ff.x0, zero_smul]; simp [dot]
    rw [hb, zero_smul, zero_sub, neg_eq_zero]
    show τ • zorn (zornConjugate x) (zorn x t') = 0
    rw [zorn_conjugate_left, ff.x0, zero_smul, smul_zero]

omit [CharP F 2] [IsAlgClosed F] in
theorem finrank_range_le_comp_add_ker {U₁ U₂ U₃ : Type*} [AddCommGroup U₁] [Module F U₁]
    [AddCommGroup U₂] [Module F U₂] [FiniteDimensional F U₂] [AddCommGroup U₃] [Module F U₃]
    (f : U₁ →ₗ[F] U₂) (g : U₂ →ₗ[F] U₃) :
    finrank F (LinearMap.range f) ≤ finrank F (LinearMap.range (g ∘ₗ f)) +
      finrank F (LinearMap.ker g) := by
  let h := g.domRestrict (LinearMap.range f)
  have e1 := h.finrank_range_add_finrank_ker
  have e2 : LinearMap.range h = LinearMap.range (g ∘ₗ f) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have e3 : finrank F (LinearMap.ker h) ≤ finrank F (LinearMap.ker g) := by
    let e : LinearMap.ker h →ₗ[F] LinearMap.ker g :=
      LinearMap.codRestrict _ ((LinearMap.range f).subtype ∘ₗ (LinearMap.ker h).subtype)
        (fun t => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp t.2))
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro t t' hh
    have h' := congrArg Subtype.val hh
    exact Subtype.val_injective (Subtype.val_injective h')
  rw [← e2]
  omega

set_option maxHeartbeats 1000000 in
/-- **The final compression is impossible.** -/
theorem impossible [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (ff : FiveFinal sp x i j k) : False := by
  classical
  set B := ff.inMap2
  set C := ff.outMap2
  set a := ff.wts2 x
  set α := ff.wtsMap2
  set G0 := ff.adjMap2 x
  set G1 := ff.adjLinMap2
  set G2 : ff.H → (ff.Z2 →ₗ[F] ff.Y2) := fun w => ff.adjQuadMap2 w
  set n : ff.H → F := fun w => zornNorm (w : Vec 8 F) * ff.det2 x
  have w₀ : ff.H := ⟨x, ff.xH⟩
  have h0 : ∀ t, C (termDiagonal a (B (G0 t))) = 0 := fun t => Subtype.ext (ff.hFwd w₀ t).1
  have h0' : ∀ t, G0 (C (termDiagonal a (B t))) = 0 := fun t => Subtype.ext (ff.hBwd w₀ t).1
  have h1 : ∀ w t, C (termDiagonal a (B (G1 w t))) + C (termDiagonal (α w) (B (G0 t))) = 0 :=
    fun w t => Subtype.ext (by rw [Submodule.coe_add]; exact (ff.hFwd w t).2.1)
  have h1' : ∀ w t, G1 w (C (termDiagonal a (B t))) + G0 (C (termDiagonal (α w) (B t))) = 0 :=
    fun w t => Subtype.ext (by rw [Submodule.coe_add]; exact (ff.hBwd w t).2.1)
  have h2 : ∀ w t, C (termDiagonal a (B (G2 w t))) + C (termDiagonal (α w) (B (G1 w t))) =
      n w • t := fun w t => Subtype.ext (by
        rw [Submodule.coe_add, Submodule.coe_smul]; exact (ff.hFwd w t).2.2)
  have h2' : ∀ w t, G2 w (C (termDiagonal a (B t))) + G1 w (C (termDiagonal (α w) (B t))) =
      n w • t := fun w t => Subtype.ext (by
        rw [Submodule.coe_add, Submodule.coe_smul]; exact (ff.hBwd w t).2.2)
  -- a polar pair in `H`
  obtain ⟨r, hr, hrne⟩ := sp.core_nonzero_on_radical i ff.hi
  set r₁ := (dot (d.a i) r)⁻¹ • r
  have hr₁ : r₁ ∈ pairOrthogonal (labelKernel d.a E) u v := Submodule.smul_mem _ _ hr
  have hir : dot (d.a i) r₁ = 1 := by rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hrne]
  have hr₁W := sp.fr.radical_le hr₁
  set p' := u - dot (d.a i) u • r₁
  set q' := v - dot (d.a i) v • r₁
  have hp'H : p' ∈ ff.H := ⟨(labelKernel d.a E).sub_mem sp.fr.hu
    ((labelKernel d.a E).smul_mem _ hr₁W), by
      change dot (d.a i) p' = 0
      rw [fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, hir, mul_one, sub_self]⟩
  have hq'H : q' ∈ ff.H := ⟨(labelKernel d.a E).sub_mem sp.fr.hv
    ((labelKernel d.a E).smul_mem _ hr₁W), by
      change dot (d.a i) q' = 0
      rw [fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, hir, mul_one, sub_self]⟩
  have hpq' : zornPolar p' q' = 1 := by
    simp only [p', q', zornPolar_sub_left, zornPolar_sub_right, zornPolar_smul_left,
      zornPolar_smul_right, sp.fr.huv, sp.fr.rad r₁ hr₁ v sp.fr.hv,
      sp.fr.rad r₁ hr₁ r₁ hr₁W, zornPolar_symm u r₁ ▸ sp.fr.rad r₁ hr₁ u sp.fr.hu]
    ring
  have hpqn : n (⟨p', hp'H⟩ + ⟨q', hq'H⟩) - n ⟨p', hp'H⟩ - n ⟨q', hq'H⟩ ≠ 0 := by
    change zornNorm (p' + q') * ff.det2 x - zornNorm p' * ff.det2 x -
      zornNorm q' * ff.det2 x ≠ 0
    have : zornNorm (p' + q') - zornNorm p' - zornNorm q' = 1 := by
      rw [zornNorm_polar, hpq']
    rw [← sub_mul, ← sub_mul, this, one_mul]
    exact ff.det0_ne
  -- a good point
  set hh := p' + q'
  have hhH : hh ∈ ff.H := ff.H.add_mem hp'H hq'H
  have hhN : zornNorm hh = 1 := by
    rw [sp.fr.norm_eq sp.sing hhH.1]
    simp only [hh, p', q', zornPolar_add_right, zornPolar_sub_right, zornPolar_smul_right,
      zornPolar_self_eq_zero, sp.fr.huv, sp.fr.vu, zornPolar_symm u r₁ ▸ sp.fr.rad r₁ hr₁ u sp.fr.hu,
      zornPolar_symm v r₁ ▸ sp.fr.rad r₁ hr₁ v sp.fr.hv]
    ring
  set Dd := minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) hh x +
    minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) x hh
  set P : F[X] := Polynomial.C (ff.det2 x) + Polynomial.C Dd * X +
    Polynomial.C (ff.det2 hh) * X ^ 2
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun q => Polynomial.coeff q 0) h0
    simp [P] at this
    exact ff.det0_ne this
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset (P.roots.toFinset ∪ {0})
  rw [Finset.mem_union, Finset.mem_singleton, not_or, Multiset.mem_toFinset] at hs₀
  have hPs : P.eval s₀ ≠ 0 := fun h0 => hs₀.1 ((Polynomial.mem_roots hP).mpr h0)
  set y₀ := x + s₀ • hh
  have hy₀H : y₀ ∈ ff.H := ff.H.add_mem ff.xH (ff.H.smul_mem _ hhH)
  have hν : zornNorm y₀ * ff.det2 y₀ ≠ 0 := by
    rw [ff.norm_det_expand hh hhH.1 s₀, hhN]
    have : s₀ ^ 2 * (1 * ff.det2 x) + s₀ ^ 3 * (1 * Dd) + s₀ ^ 4 * (1 * ff.det2 hh) =
        s₀ ^ 2 * P.eval s₀ := by
      simp [P]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hs₀.2) hPs
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have e : (ff.adjMap2 y₀ (C (termDiagonal (ff.wts2 y₀) (B t))) : Vec 8 F) =
        (zornNorm y₀ * ff.det2 y₀) • (t : Vec 8 F) := by
      rw [ff.adjMap2_apply, ff.slice2 hy₀H]
      exact ff.adj_slice2 _ _ t.2
    rw [ht, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero] at e
    exact Subtype.ext ((smul_eq_zero.mp e.symm).resolve_left hν)
  have hC : Function.Surjective C := by
    intro t
    refine ⟨(zornNorm y₀ * ff.det2 y₀)⁻¹ • termDiagonal (ff.wts2 y₀) (B (ff.adjMap2 y₀ t)), ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, ff.slice2 hy₀H, ff.adjMap2_apply, ff.slice_adj2 _ _ t.2,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  -- dimensions
  have hu0U := ff.u0_U
  have hY6 : finrank F ff.Y2 = 6 := by
    have := finrank_inf_dot_ker sp.U (d.b j) ⟨_, hu0U, ff.hτ⟩
    rw [sp.finrank_U] at this
    change finrank F ff.Y2 + 1 = 7 at this
    omega
  have hZ6 : finrank F ff.Z2 = 6 := by
    have := finrank_inf_functional_ker sp.V ff.phiL ⟨d.c k, sp.c_mem_V k ff.hk, ff.hμ⟩
    rw [sp.finrank_V] at this
    change finrank F ff.Z2 + 1 = 7 at this
    omega
  have hKerC : finrank F (LinearMap.ker C) + 6 = 8 := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC, finrank_top, hZ6, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, ff.core2_card] at h
    omega
  -- the kernel of the base slice
  set K := LinearMap.ker (zornLeft x)
  have hK4 : finrank F K = 4 := by
    have h := (zornLeft x).finrank_range_add_finrank_ker
    rw [zornLeft_four_at_null ff.hx ff.x0, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    change 4 + finrank F K = 8 at h
    omega
  have hyK : y ∈ K := sp.y_in_radical_kernel ff.hxR
  have hu0K : zorn (zornConjugate x) (d.c e₂) ∈ K := by
    change zorn x (zorn (zornConjugate x) (d.c e₂)) = 0
    rw [zorn_left_conjugate, ff.x0, zero_smul]
  have hKU : finrank F ↥(K ⊓ sp.U) = 3 := by
    have := finrank_inf_dot_ker K (d.b e₁) ⟨y, hyK, by rw [sp.hy1]; exact one_ne_zero⟩
    rw [hK4] at this
    change finrank F ↥(K ⊓ sp.U) + 1 = 4 at this
    omega
  have hKY : finrank F ↥((K ⊓ sp.U) ⊓ LinearMap.ker (dotLinear (d.b j))) = 2 := by
    have := finrank_inf_dot_ker (K ⊓ sp.U) (d.b j) ⟨_, ⟨hu0K, hu0U⟩, ff.hτ⟩
    rw [hKU] at this
    omega
  have hKerA : finrank F (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B)) = 2 := by
    have hle : (K ⊓ sp.U) ⊓ LinearMap.ker (dotLinear (d.b j)) ≤ ff.Y2 :=
      fun t ht => ⟨ht.1.2, ht.2⟩
    have hk : LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B) =
        ((K ⊓ sp.U) ⊓ LinearMap.ker (dotLinear (d.b j))).comap ff.Y2.subtype := by
      ext t
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
      have e := ff.slice2 ff.xH t
      rw [ff.slice_at_x] at e
      constructor
      · intro h
        refine ⟨⟨?_, t.2.1⟩, t.2.2⟩
        change zorn x t = 0
        rw [← e]
        exact congrArg Subtype.val h
      · intro h
        apply Subtype.ext
        change (C (termDiagonal a (B t)) : Vec 8 F) = 0
        rw [e]
        exact h.1.1
    rw [hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hKY]
  have hRankA : finrank F (LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B)) = 4 := by
    have h := (C ∘ₗ termDiagonal a ∘ₗ B).finrank_range_add_finrank_ker
    rw [hY6, hKerA] at h
    omega
  -- the adjugate coefficient
  have hRL4 : finrank F (LinearMap.range (zornLeft x)) = 4 := zornLeft_four_at_null ff.hx ff.x0
  have hkG : LinearMap.ker G0 = (LinearMap.range (zornLeft x)).comap ff.Z2.subtype := by
    ext t
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
      ← ff.adj2_kernel t t.2]
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  have hKG4 : finrank F (LinearMap.ker G0) = 4 := by
    rw [hkG, (Submodule.comapSubtypeEquivOfLe ff.range_Lx_le_Z2).finrank_eq, hRL4]
  have hG0 : finrank F (LinearMap.range G0) = 2 := by
    have h := G0.finrank_range_add_finrank_ker
    rw [hKG4, hZ6] at h
    omega
  have hRangeA : LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) =
      (LinearMap.range (zornLeft x)).comap ff.Z2.subtype := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨t, rfl⟩
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      change (C (termDiagonal a (B t)) : Vec 8 F) ∈ _
      rw [ff.slice2 ff.xH t, ff.slice_at_x]
      exact ⟨t, rfl⟩
    · rw [(Submodule.comapSubtypeEquivOfLe ff.range_Lx_le_Z2).finrank_eq, hRL4, hRankA]
  have hExactIn : ∀ t, G0 t = 0 → t ∈ LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) := by
    intro t ht
    rw [hRangeA, ← hkG]
    exact ht
  have hRangeG : LinearMap.range G0 = LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨t, rfl⟩
      exact h0 t
    · rw [hG0, hKerA]
  have hExactOut : ∀ y', C (termDiagonal a (B y')) = 0 → ∃ t, y' = G0 t := by
    intro y' hy'
    have : y' ∈ LinearMap.range G0 := by rw [hRangeG]; exact hy'
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht.symm⟩
  -- inactive labels
  have hAlpha : ∀ s : ff.core2, ∃ w : ff.H, α w s ≠ 0 := by
    intro s
    obtain ⟨hsc, hsi, _, _⟩ := (ff.mem_core2 s.1).mp s.2
    obtain ⟨w, hw, hne⟩ := sp.other_nonzero_on_hyper h12 i s.1 ff.hi hsc (Ne.symm hsi)
    exact ⟨⟨w, hw⟩, hne⟩
  have hUniq : ∀ s s' : ff.core2, a s = 0 → a s' = 0 → s = s' := by
    intro s s' hs hs'
    obtain ⟨hsc, hsi, _, _⟩ := (ff.mem_core2 s.1).mp s.2
    obtain ⟨hsc', hsi', _, _⟩ := (ff.mem_core2 s'.1).mp s'.2
    exact Subtype.ext (ff.hG s.1 hsc s'.1 hsc' hsi hsi' hs hs')
  have hJcard : (Finset.univ.filter (fun s : ff.core2 => a s = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s hs s' hs'
    exact hUniq s s' (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hs').2
  by_cases hAll : ∀ s : ff.core2, a s ≠ 0
  · -- all labels active
    have hCD : Function.Surjective (C ∘ₗ termDiagonal a) := by
      intro t
      obtain ⟨r', hr'⟩ := hC t
      refine ⟨fun m => (a m)⁻¹ * r' m, ?_⟩
      change C (termDiagonal a _) = t
      have : termDiagonal a (fun m => (a m)⁻¹ * r' m) = r' := by
        funext m
        change a m * ((a m)⁻¹ * r' m) = r' m
        rw [← mul_assoc, mul_inv_cancel₀ (hAll m), one_mul]
      rw [this, hr']
    have hcount := schur_count_input B C a α G0 G1 G2 n h0 h0' h1 h1' h2 h2'
      ⟨p', hp'H⟩ ⟨q', hq'H⟩ hpqn hB (fun s hs => absurd hs (hAll s)) hCD hExactIn
    have hJ0 : (Finset.univ.filter (fun s : ff.core2 => a s = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ => hAll s
    rw [hG0, hY6, hRankA, hJ0] at hcount
    omega
  · push Not at hAll
    obtain ⟨ℓ, hℓ⟩ := hAll
    have hOnly : ∀ s : ff.core2, a s = 0 → s = ℓ := fun s hs => hUniq s ℓ hs hℓ
    by_cases hBdef : ∃ y', B y' = Pi.single ℓ 1
    · by_cases hCdef : ∀ u' ∈ LinearMap.ker C, u' ℓ = 0
      · -- both deficiencies: contradiction
        exfalso
        obtain ⟨yℓ, hyℓ⟩ := hBdef
        have hA0 : C (termDiagonal a (B yℓ)) = 0 := by
          rw [hyℓ, termDiagonal_single, hℓ, zero_smul, map_zero]
        obtain ⟨t₀, ht₀⟩ := hExactOut yℓ hA0
        obtain ⟨w, hw⟩ := hAlpha ℓ
        have hres := schur_output_residue B C a α G0 G1 h1 ℓ hℓ hCdef w hw t₀
        rw [← ht₀, hyℓ] at hres
        simp at hres
      · -- input side only
        push Not at hCdef
        obtain ⟨u₁, hu₁, hu₁ℓ⟩ := hCdef
        have hCe : C (Pi.single ℓ 1) ∈ LinearMap.range (C ∘ₗ termDiagonal a) := by
          set v' : ff.core2 → F := Pi.single ℓ 1 - (u₁ ℓ)⁻¹ • u₁
          have hv'ℓ : v' ℓ = 0 := by
            simp [v', inv_mul_cancel₀ hu₁ℓ]
          refine ⟨fun m => (a m)⁻¹ * v' m, ?_⟩
          change C (termDiagonal a _) = _
          have hD : termDiagonal a (fun m => (a m)⁻¹ * v' m) = v' := by
            funext m
            change a m * ((a m)⁻¹ * v' m) = v' m
            by_cases hm : m = ℓ
            · rw [hm, hv'ℓ, mul_zero, mul_zero]
            · have ham : a m ≠ 0 := fun h => hm (hOnly m h)
              rw [← mul_assoc, mul_inv_cancel₀ ham, one_mul]
          rw [hD]
          simp only [v', map_sub, map_smul, LinearMap.mem_ker.mp hu₁, smul_zero, sub_zero]
        have hCD : Function.Surjective (C ∘ₗ termDiagonal a) := by
          rw [← LinearMap.range_eq_top, eq_top_iff]
          intro t _
          obtain ⟨r', rfl⟩ := hC t
          have hr' : r' = termDiagonal a (termDiagonal (fun m => (a m)⁻¹) r') +
              r' ℓ • Pi.single ℓ 1 := by
            funext m
            change r' m = a m * ((a m)⁻¹ * r' m) + r' ℓ * (Pi.single ℓ (1 : F) : ff.core2 → F) m
            by_cases hm : m = ℓ
            · subst hm; rw [hℓ]; simp
            · have ham : a m ≠ 0 := fun h => hm (hOnly m h)
              rw [Pi.single_eq_of_ne hm, mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ ham,
                one_mul]
          rw [hr', map_add, map_smul]
          exact Submodule.add_mem _ ⟨_, rfl⟩ (Submodule.smul_mem _ _ hCe)
        have hcount := schur_count_input B C a α G0 G1 G2 n h0 h0' h1 h1' h2 h2'
          ⟨p', hp'H⟩ ⟨q', hq'H⟩ hpqn hB
          (fun s hs => by rw [hOnly s hs]; exact ⟨hBdef, hAlpha ℓ⟩) hCD hExactIn
        rw [hG0, hY6, hRankA] at hcount
        omega
    · push Not at hBdef
      have hDB : Function.Injective (termDiagonal a ∘ₗ B) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro t ht
        have hBt : B t = B t ℓ • Pi.single ℓ 1 := by
          funext m
          by_cases hm : m = ℓ
          · subst hm; simp
          · have ham : a m ≠ 0 := fun h => hm (hOnly m h)
            have := congrFun ht m
            change a m * B t m = 0 at this
            rw [Pi.smul_apply, Pi.single_eq_of_ne hm, smul_zero]
            exact (mul_eq_zero.mp this).resolve_left ham
        set c := B t ℓ with hc_def
        by_cases hc : c = 0
        · rw [hc, zero_smul] at hBt
          exact hB (hBt.trans (map_zero B).symm)
        · exfalso
          apply hBdef (c⁻¹ • t)
          rw [map_smul, hBt, smul_smul, inv_mul_cancel₀ hc, one_smul]
      by_cases hCdef : ∀ u' ∈ LinearMap.ker C, u' ℓ = 0
      · -- output side only
        have hcount := schur_count_output B C a α G0 G1 G2 n h0 h0' h1 h1' h2 h2'
          ⟨p', hp'H⟩ ⟨q', hq'H⟩ hpqn hB
          (fun s hs => by rw [hOnly s hs]; exact ⟨hCdef, hAlpha ℓ⟩) hDB hExactOut
        have hAct := finrank_range_active_columns_ge C a
        rw [LinearMap.range_eq_top.mpr hC, finrank_top, hZ6] at hAct
        have hlow := finrank_range_le_comp_add_ker (C ∘ₗ termDiagonal a) G0
        rw [hKG4] at hlow
        rw [hKerA] at hcount
        omega
      · -- neither deficiency: the base slice would have rank at least five
        push Not at hCdef
        obtain ⟨u₁, hu₁, hu₁ℓ⟩ := hCdef
        set R' := LinearMap.range (termDiagonal a ∘ₗ B)
        have hR'6 : finrank F R' = 6 := by rw [LinearMap.finrank_range_of_inj hDB, hY6]
        have hR'ℓ : ∀ r ∈ R', r ℓ = 0 := by
          rintro _ ⟨t, rfl⟩
          change a ℓ * B t ℓ = 0
          rw [hℓ, zero_mul]
        have hle : (R' ⊓ LinearMap.ker C) ⊔ Submodule.span F {u₁} ≤ LinearMap.ker C :=
          sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₁)
        have hdisj : (R' ⊓ LinearMap.ker C) ⊓ Submodule.span F {u₁} = ⊥ := by
          rw [eq_bot_iff]
          intro r hr
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr.2
          have := hR'ℓ _ hr.1.1
          rw [Pi.smul_apply, smul_eq_mul] at this
          rw [(mul_eq_zero.mp this).resolve_right hu₁ℓ, zero_smul]
          exact Submodule.zero_mem _
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq (R' ⊓ LinearMap.ker C)
          (Submodule.span F {u₁})
        rw [hdisj, finrank_bot, finrank_span_singleton (by
          intro h0; rw [h0] at hu₁ℓ; exact hu₁ℓ rfl)] at hdim
        have hmono := Submodule.finrank_mono hle
        -- the kernel of the slice embeds into `R' ⊓ ker C`
        have hemb : finrank F (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B)) ≤
            finrank F ↥(R' ⊓ LinearMap.ker C) := by
          let e : LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B) →ₗ[F] ↥(R' ⊓ LinearMap.ker C) :=
            LinearMap.codRestrict _ ((termDiagonal a ∘ₗ B) ∘ₗ
              (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B)).subtype)
              (fun t => ⟨⟨t, rfl⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp t.2)⟩)
          apply LinearMap.finrank_le_finrank_of_injective (f := e)
          intro t t' h
          apply Subtype.val_injective
          apply hDB
          exact congrArg Subtype.val h
        omega

end FiveFinal

end OctonionRank
