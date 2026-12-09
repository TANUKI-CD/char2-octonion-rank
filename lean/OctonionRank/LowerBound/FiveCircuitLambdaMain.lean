import OctonionRank.LowerBound.FiveCircuitLambda

/-! Proof that `λ` vanishes on the polar radical. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

theorem finrank_U (sp : FiveSparse d E u v e₁ e₂ y z) : finrank F sp.U = 7 := by
  have hs : Function.Surjective (dotLinear (d.b e₁)) := fun c =>
    ⟨c • y, by rw [map_smul]; change c * dot (d.b e₁) y = c; rw [sp.hy1, mul_one]⟩
  have h := (dotLinear (d.b e₁)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change finrank F (LinearMap.ker (dotLinear (d.b e₁))) = 7
  omega

theorem finrank_V (sp : FiveSparse d E u v e₁ e₂ y z) : finrank F sp.V = 7 := by
  have hs : Function.Surjective (dotLinear z) := fun c =>
    ⟨c • d.c e₂, by
      rw [map_smul]; change c * dot z (d.c e₂) = c
      rw [fiveCircuit_dot_comm, sp.hz2, mul_one]⟩
  have h := (dotLinear z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change finrank F (LinearMap.ker (dotLinear z)) = 7
  omega

theorem core_card (sp : FiveSparse d E u v e₁ e₂ y z) : sp.core.card = 11 := by
  have h1 : e₁ ∈ Finset.univ \ E := by simpa using sp.h1E
  have h2 : e₂ ∈ (Finset.univ \ E).erase e₁ :=
    Finset.mem_erase.mpr ⟨sp.ne.symm, by simpa using sp.h2E⟩
  change (((Finset.univ \ E).erase e₁).erase e₂).card = 11
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, sp.fr.local_card]

/-- The adjugate kernel at a radical input with `λ(x) ≠ 0` is the image of the slice. -/
theorem adj_kernel (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) (hx : x ≠ 0) (hlam : sp.lam x ≠ 0)
    (t : Vec 8 F) (ht : t ∈ sp.V) : sp.adj x t = 0 ↔ t ∈ LinearMap.range (zornLeft x) := by
  have hx0 : zornNorm x = 0 := sp.sing x hxR
  have hxc : zornConjugate x ≠ 0 := zornConjugate_ne_zero' hx
  have hxc0 : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, hx0]
  have hK : LinearMap.ker (zornLeft (zornConjugate x)) = LinearMap.range (zornLeft x) := by
    have := zornLeft_ker_eq_range_conjugate hxc hxc0
    rwa [zornConjugate_involutive] at this
  constructor
  · intro h0
    set c := dot (d.b e₁) (zorn (zornConjugate x) t)
    have h1 : zorn (zornConjugate x) (sp.lam x • t - c • d.c e₂) = 0 := by
      change zornLeft (zornConjugate x) _ = 0
      rw [map_sub, map_smul, map_smul]
      have : sp.lam x • zorn (zornConjugate x) t - c • zorn (zornConjugate x) (d.c e₂) = 0 := h0
      exact this
    have hmem : sp.lam x • t - c • d.c e₂ ∈ LinearMap.range (zornLeft x) := by
      rw [← hK]; exact h1
    obtain ⟨t', ht'⟩ := hmem
    have hd := sp.z_kills_radical_products hxR t'
    change dot (zorn x t') z = 0 at hd
    have ht'' : zorn x t' = sp.lam x • t - c • d.c e₂ := ht'
    rw [ht'', dot_sub_smul_left, (sp.mem_V t).mp ht, sp.hz2] at hd
    have hc : c = 0 := by simpa using hd
    have h2 : sp.lam x • zorn (zornConjugate x) t = 0 := by
      have : sp.lam x • zorn (zornConjugate x) t - c • zorn (zornConjugate x) (d.c e₂) = 0 := h0
      rwa [hc, zero_smul, sub_zero] at this
    have h3 : zorn (zornConjugate x) t = 0 := (smul_eq_zero.mp h2).resolve_left hlam
    rw [← hK]; exact h3
  · rintro ⟨t', rfl⟩
    change sp.lam x • zorn (zornConjugate x) (zorn x t') -
      dot (d.b e₁) (zorn (zornConjugate x) (zorn x t')) • zorn (zornConjugate x) (d.c e₂) = 0
    rw [zorn_conjugate_left, hx0, zero_smul, smul_zero]
    simp [dot]

/-- A regular point of `W` where `λ` is nonzero, near a radical point with `λ(x) ≠ 0`. -/
theorem exists_good_point (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) (hlam : sp.lam x ≠ 0) :
    ∃ y₀ ∈ labelKernel d.a E, zornNorm y₀ * sp.lam y₀ ≠ 0 := by
  classical
  have hxW := sp.fr.radical_le hxR
  have hx0 : zornNorm x = 0 := sp.sing x hxR
  set h := u + v
  have hhW : h ∈ labelKernel d.a E := (labelKernel d.a E).add_mem sp.fr.hu sp.fr.hv
  have hN1 : zornNorm h = 1 := by
    rw [zornNorm_add, sp.fr.hu0, sp.fr.hv0, sp.fr.huv]; ring
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, -(sp.lam x / sp.lam h)} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  refine ⟨x + s • h, (labelKernel d.a E).add_mem hxW ((labelKernel d.a E).smul_mem s hhW), ?_⟩
  rw [zornNorm_add, zornNorm_smul, hx0, zornPolar_smul_right, sp.fr.rad x hxR h hhW, hN1,
    sp.lam_add, sp.lam_smul]
  simp only [zero_add, mul_zero, add_zero, mul_one]
  refine mul_ne_zero (pow_ne_zero _ hs.1) ?_
  intro h0
  by_cases hl : sp.lam h = 0
  · rw [hl, mul_zero, add_zero] at h0; exact hlam h0
  · apply hs.2
    field_simp
    linear_combination h0

/-- **Vanishing of `λ`** at a single radical point: if all core labels are active at `x`,
then `λ(x) = 0`. -/
theorem lam_eq_zero_of_active (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v)
    (hAct : ∀ i : sp.core, sp.wts x i ≠ 0) : sp.lam x = 0 := by
  classical
  by_contra hlam
  set W := labelKernel d.a E
  have hxW := sp.fr.radical_le hxR
  have hx0 : zornNorm x = 0 := sp.sing x hxR
  have hx : x ≠ 0 := by
    rintro rfl
    have := sp.lam_smul 0 0
    rw [zero_smul, zero_mul] at this
    exact hlam this
  set B := sp.inMap
  set C := sp.outMap
  set a := sp.wts x
  have hNl : ∀ w ∈ W, ∀ s : F, zornNorm (x + s • w) * sp.lam (x + s • w) =
      s ^ 2 * (zornNorm w * sp.lam x) + s ^ 3 * (zornNorm w * sp.lam w) := by
    intro w hw s
    rw [zornNorm_add, zornNorm_smul, hx0, zornPolar_smul_right, sp.fr.rad x hxR w hw,
      sp.lam_add, sp.lam_smul]
    ring
  -- coefficients of the forward identity
  have hFwd : ∀ (w : W) (t : sp.V),
      (C (termDiagonal a (B (sp.adjMap x t))) : Vec 8 F) = 0 ∧
      (C (termDiagonal a (B (sp.adj1Map x W w t))) : Vec 8 F) +
        (C (termDiagonal (sp.wts w) (B (sp.adjMap x t))) : Vec 8 F) = 0 ∧
      (C (termDiagonal a (B (sp.adjMap w t))) : Vec 8 F) +
        (C (termDiagonal (sp.wts w) (B (sp.adj1Map x W w t))) : Vec 8 F) =
          (zornNorm (w : Vec 8 F) * sp.lam x) • (t : Vec 8 F) := by
    intro w t
    have key : ∀ s : F,
        (C (termDiagonal a (B (sp.adjMap x t))) : Vec 8 F) +
        s • ((C (termDiagonal a (B (sp.adj1Map x W w t))) : Vec 8 F) +
          (C (termDiagonal (sp.wts w) (B (sp.adjMap x t))) : Vec 8 F)) +
        s ^ 2 • ((C (termDiagonal a (B (sp.adjMap w t))) : Vec 8 F) +
          (C (termDiagonal (sp.wts w) (B (sp.adj1Map x W w t))) : Vec 8 F) -
          (zornNorm (w : Vec 8 F) * sp.lam x) • (t : Vec 8 F)) +
        s ^ 3 • ((C (termDiagonal (sp.wts w) (B (sp.adjMap w t))) : Vec 8 F) -
          (zornNorm (w : Vec 8 F) * sp.lam w) • (t : Vec 8 F)) = 0 := by
      intro s
      have hy : x + s • (w : Vec 8 F) ∈ W := W.add_mem hxW (W.smul_mem s w.2)
      have e := sp.slice_eq hy (sp.adjMap (x + s • (w : Vec 8 F)) t)
      rw [sp.adjMap_apply, sp.slice_adj _ _ t.2, hNl w w.2 s, sp.wts_add_smul,
        sp.adjMap_expand x w W w.2 s, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, slice_expand3] at e
      simp only [Submodule.coe_add, Submodule.coe_smul] at e
      rw [← sub_eq_zero] at e
      rw [← e]
      module
    obtain ⟨c0, c1, c2, _⟩ := cubic_vector_coeffs_zero _ _ _ _ key
    exact ⟨c0, c1, sub_eq_zero.mp c2⟩
  have hBwd : ∀ (w : W) (x' : sp.U),
      (sp.adjMap x (C (termDiagonal a (B x'))) : Vec 8 F) = 0 ∧
      (sp.adj1Map x W w (C (termDiagonal a (B x'))) : Vec 8 F) +
        (sp.adjMap x (C (termDiagonal (sp.wts w) (B x'))) : Vec 8 F) = 0 ∧
      (sp.adjMap w (C (termDiagonal a (B x'))) : Vec 8 F) +
        (sp.adj1Map x W w (C (termDiagonal (sp.wts w) (B x'))) : Vec 8 F) =
          (zornNorm (w : Vec 8 F) * sp.lam x) • (x' : Vec 8 F) := by
    intro w x'
    have key : ∀ s : F,
        (sp.adjMap x (C (termDiagonal a (B x'))) : Vec 8 F) +
        s • ((sp.adj1Map x W w (C (termDiagonal a (B x'))) : Vec 8 F) +
          (sp.adjMap x (C (termDiagonal (sp.wts w) (B x'))) : Vec 8 F)) +
        s ^ 2 • ((sp.adjMap w (C (termDiagonal a (B x'))) : Vec 8 F) +
          (sp.adj1Map x W w (C (termDiagonal (sp.wts w) (B x'))) : Vec 8 F) -
          (zornNorm (w : Vec 8 F) * sp.lam x) • (x' : Vec 8 F)) +
        s ^ 3 • ((sp.adjMap w (C (termDiagonal (sp.wts w) (B x'))) : Vec 8 F) -
          (zornNorm (w : Vec 8 F) * sp.lam w) • (x' : Vec 8 F)) = 0 := by
      intro s
      have hy : x + s • (w : Vec 8 F) ∈ W := W.add_mem hxW (W.smul_mem s w.2)
      have e : (sp.adjMap (x + s • (w : Vec 8 F))
          (C (termDiagonal (sp.wts (x + s • (w : Vec 8 F))) (B x'))) : Vec 8 F) =
          (zornNorm (x + s • (w : Vec 8 F)) * sp.lam (x + s • (w : Vec 8 F))) • (x' : Vec 8 F) := by
        rw [sp.adjMap_apply, sp.slice_eq hy]
        exact sp.adj_slice _ _ x'.2
      rw [hNl w w.2 s, sp.wts_add_smul, sp.adjMap_expand x w W w.2 s, adj_expand3] at e
      simp only [Submodule.coe_add, Submodule.coe_smul] at e
      rw [← sub_eq_zero] at e
      rw [← e]
      module
    obtain ⟨c0, c1, c2, _⟩ := cubic_vector_coeffs_zero _ _ _ _ key
    exact ⟨c0, c1, sub_eq_zero.mp c2⟩
  have w₀ : W := ⟨u, sp.fr.hu⟩
  -- the polarized Schur inequality
  have hPol := schur_polarized_rank_bound B C a (sp.wtsMap W) (sp.adjMap x) (sp.adj1Map x W)
    (fun w => sp.adjMap w) (fun w => zornNorm (w : Vec 8 F) * sp.lam x)
    (fun t => Subtype.ext (hFwd w₀ t).1)
    (fun x' => Subtype.ext (hBwd w₀ x').1)
    (fun w t => Subtype.ext (by
      rw [Submodule.coe_add]; exact (hFwd w t).2.1))
    (fun w x' => Subtype.ext (by
      rw [Submodule.coe_add]; exact (hBwd w x').2.1))
    (fun w t => Subtype.ext (by
      rw [Submodule.coe_add, Submodule.coe_smul]; exact (hFwd w t).2.2))
    (fun w x' => Subtype.ext (by
      rw [Submodule.coe_add, Submodule.coe_smul]; exact (hBwd w x').2.2))
    (fun j hj => absurd hj (hAct j)) ⟨u, sp.fr.hu⟩ ⟨v, sp.fr.hv⟩ (by
      change zornNorm (u + v) * sp.lam x - zornNorm u * sp.lam x - zornNorm v * sp.lam x ≠ 0
      rw [zornNorm_add, sp.fr.hu0, sp.fr.hv0, sp.fr.huv]
      simpa using hlam)
  -- injectivity and surjectivity of the core maps
  obtain ⟨y₀, hy₀W, hν⟩ := sp.exists_good_point hxR hlam
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x' hx'
    have e : (sp.adjMap y₀ (C (termDiagonal (sp.wts y₀) (B x'))) : Vec 8 F) =
        (zornNorm y₀ * sp.lam y₀) • (x' : Vec 8 F) := by
      rw [sp.adjMap_apply, sp.slice_eq hy₀W]
      exact sp.adj_slice _ _ x'.2
    rw [hx', map_zero, map_zero, map_zero, ZeroMemClass.coe_zero] at e
    exact Subtype.ext ((smul_eq_zero.mp e.symm).resolve_left hν)
  have hC : Function.Surjective C := by
    intro t
    refine ⟨(zornNorm y₀ * sp.lam y₀)⁻¹ • termDiagonal (sp.wts y₀) (B (sp.adjMap y₀ t)), ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, sp.slice_eq hy₀W, sp.adjMap_apply, sp.slice_adj _ _ t.2,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  have hCD : Function.Surjective (C ∘ₗ termDiagonal a) := by
    intro t
    obtain ⟨r, hr⟩ := hC t
    refine ⟨fun i => (a i)⁻¹ * r i, ?_⟩
    change C (termDiagonal a _) = t
    have : termDiagonal a (fun i => (a i)⁻¹ * r i) = r := by
      funext i
      change a i * ((a i)⁻¹ * r i) = r i
      rw [← mul_assoc, mul_inv_cancel₀ (hAct i), one_mul]
    rw [this, hr]
  have hDB : finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr, finrank_bot]
    intro x₁ x₂ h
    apply hB
    funext i
    have := congrFun h i
    change a i * B x₁ i = a i * B x₂ i at this
    exact mul_left_cancel₀ (hAct i) this
  have hLead := schur_lead_rank_ge B C a (sp.adjMap x) hCD
  -- the rank of `Adj(x)`
  have hRangeV : LinearMap.range (zornLeft x) ≤ sp.V := by
    rintro _ ⟨t, rfl⟩
    exact (sp.mem_V _).mpr (sp.z_kills_radical_products hxR t)
  have hG0 : finrank F (LinearMap.range (sp.adjMap x)) = 3 := by
    have hk : LinearMap.ker (sp.adjMap x) = (LinearMap.range (zornLeft x)).comap sp.V.subtype := by
      ext t
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
      rw [← sp.adj_kernel hxR hx hlam t t.2]
      constructor
      · intro h; have := congrArg Subtype.val h; exact this
      · intro h; exact Subtype.ext h
    have h1 := (sp.adjMap x).finrank_range_add_finrank_ker
    rw [hk, (Submodule.comapSubtypeEquivOfLe hRangeV).finrank_eq, zornLeft_four_at_null hx hx0,
      sp.finrank_V] at h1
    omega
  -- the comparison
  have hComp := schur_comparison_rank_add_le B C a hB (fun j hj => absurd hj (hAct j))
  have hCW : termDiagonal (completedWeights a) = termDiagonal a := by
    congr 1
    funext i
    simp [completedWeights, hAct i]
  rw [hCW] at hComp
  have hKer : finrank F (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B)) = 3 := by
    set K := LinearMap.ker (zornLeft x)
    have hk : LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B) = (K ⊓ sp.U).comap sp.U.subtype := by
      ext x'
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
      have e := sp.slice_eq hxW x'
      have hp : sp.proj (zorn x x') = zorn x x' := by
        rw [proj, sp.z_kills_radical_products hxR, zero_smul, sub_zero]
      rw [hp] at e
      constructor
      · intro h
        refine ⟨?_, x'.2⟩
        change zorn x x' = 0
        rw [← e]
        have := congrArg Subtype.val h
        exact this
      · intro h
        apply Subtype.ext
        change (C (termDiagonal a (B x')) : Vec 8 F) = 0
        rw [e]
        exact h.1
    rw [hk, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq]
    have hK4 : finrank F K = 4 := by
      have h := (zornLeft x).finrank_range_add_finrank_ker
      rw [zornLeft_four_at_null hx hx0, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      change 4 + finrank F K = 8 at h
      omega
    let f := (dotLinear (d.b e₁)).domRestrict K
    have hyK : y ∈ K := sp.y_in_radical_kernel hxR
    have hf : Function.Surjective f := fun c =>
      ⟨c • ⟨y, hyK⟩, by
        change dotLinear (d.b e₁) (c • y) = c
        rw [map_smul]; change c * dot (d.b e₁) y = c; rw [sp.hy1, mul_one]⟩
    have h1 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self, hK4] at h1
    have hfk : LinearMap.ker f = (K ⊓ sp.U).comap K.subtype := by
      ext t
      simp [f, LinearMap.mem_ker, U]
    rw [hfk, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
    omega
  have hKerC : finrank F (LinearMap.ker C) + 7 = 11 := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC, finrank_top, sp.finrank_V,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, sp.core_card] at h
    omega
  omega

/-- **Vanishing of `λ`.** The form `λ(w) = q(L̄_w p)` vanishes on the polar radical. -/
theorem lam_vanishes (sp : FiveSparse d E u v e₁ e₂ y z) :
    ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, sp.lam r = 0 := by
  classical
  by_contra! hne
  obtain ⟨r₀, hr₀, hr₀ne⟩ := hne
  set R := pairOrthogonal (labelKernel d.a E) u v
  let ℓ : Vec 8 F := fun i => sp.lamLin (fun j => if i = j then 1 else 0)
  have hℓ : ∀ x, dot ℓ x = sp.lam x := by
    intro x
    rw [← lamLin_apply, LinearMap.pi_apply_eq_sum_univ sp.lamLin x]
    simp only [dot, smul_eq_mul, ℓ]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let a' : Fin 19 → Vec 8 F := Fin.cons ℓ d.a
  obtain ⟨x, hxR, hxA⟩ := exists_pencil_input_realizing_support a' R sp.fr.rad2
  have hAct' : ∀ k : Fin 19, (∃ r ∈ R, dot (a' k) r ≠ 0) → dot (a' k) x ≠ 0 := by
    intro k hk
    have hmem : k ∈ subspaceSupport a' R := (mem_subspaceSupport _ _ _).mpr hk
    rw [← hxA] at hmem
    exact (mem_activeVectorLabels _ _ _).mp hmem
  have hlam : sp.lam x ≠ 0 := by
    have := hAct' 0 ⟨r₀, hr₀, by simpa [a', hℓ] using hr₀ne⟩
    simpa [a', hℓ] using this
  apply hlam
  apply sp.lam_eq_zero_of_active hxR
  intro i
  obtain ⟨hiE, hi1, hi2⟩ := (sp.mem_core i.1).mp i.2
  have hnz : ∃ r ∈ R, dot (d.a i.1) r ≠ 0 := by
    by_contra! hall
    rcases sp.only i.1 hiE hall with h | h
    · exact hi1 h
    · exact hi2 h
  have := hAct' i.1.succ (by simpa [a'] using hnz)
  change dot (d.a i.1) x ≠ 0
  simpa [a'] using this

end FiveSparse

end OctonionRank
