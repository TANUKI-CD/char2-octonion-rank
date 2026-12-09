import OctonionRank.LowerBound.FiveCircuitRadical

/-! The label count at a null radical input when every inactive label is essential for the
output factors, so that it has a zero coordinate on every relation among the output columns.
This is the transposed form of `zorn_radical_label_count`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Leading numerator bound without surjectivity: `rank (G0 ∘ C ∘ D) ≤ rank X0 + dim ker (D ∘ B)`. -/
theorem schur_lead_rank_ge' [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (G0 : Z →ₗ[F] Y) :
    finrank F (LinearMap.range (G0 ∘ₗ C ∘ₗ termDiagonal a)) ≤
      finrank F (LinearMap.range (schurLead B C a G0)) +
        finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) := by
  set f := termDiagonal a ∘ₗ B
  set R := LinearMap.range (G0 ∘ₗ C ∘ₗ termDiagonal a)
  have hRange : LinearMap.range (schurLead B C a G0) = R.map f := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨-G0 (C (termDiagonal a v)), ⟨-v, ?_⟩, ?_⟩
      · simp
      · simp [f]
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨-v, ?_⟩
      simp [f]
  let g := f.domRestrict R
  have h1 := g.finrank_range_add_finrank_ker
  have h2 : LinearMap.range g = R.map f := LinearMap.range_domRestrict _ _
  have h3 : finrank F (LinearMap.ker g) ≤ finrank F (LinearMap.ker f) := by
    let e : LinearMap.ker g →ₗ[F] LinearMap.ker f :=
      LinearMap.codRestrict (LinearMap.ker f) (R.subtype ∘ₗ (LinearMap.ker g).subtype)
        (fun y => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2))
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro y y' h
    have h' := congrArg Subtype.val h
    exact Subtype.val_injective (Subtype.val_injective h')
  rw [hRange, ← h2]
  omega

/-- The active output columns span all but at most the number of inactive labels. -/
theorem finrank_range_active_columns_ge [DecidableEq F] [FiniteDimensional F Z]
    (C : (ι → F) →ₗ[F] Z) (a : ι → F) :
    finrank F (LinearMap.range C) ≤ finrank F (LinearMap.range (C ∘ₗ termDiagonal a)) +
      (Finset.univ.filter (fun j => a j = 0)).card := by
  classical
  set J := Finset.univ.filter (fun j => a j = 0)
  set T := Submodule.span F ((J.image (fun j => C (Pi.single j (1 : F))) : Finset Z) : Set Z)
  have hle : LinearMap.range C ≤ LinearMap.range (C ∘ₗ termDiagonal a) ⊔ T := by
    rintro _ ⟨v, rfl⟩
    have hv : v = termDiagonal a (termDiagonal (fun i => (a i)⁻¹) v) +
        ∑ j ∈ J, v j • Pi.single j (1 : F) := by
      funext i
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, J]
      change v i = a i * ((a i)⁻¹ * v i) + _
      by_cases h : a i = 0
      · simp [h]
      · simp [h]
    rw [hv, map_add, map_sum]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.sum_mem _ fun j hj => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by
      simp only [Finset.coe_image]; exact ⟨j, hj, rfl⟩))
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (C ∘ₗ termDiagonal a)) T
  have h3 : finrank F T ≤ J.card := by
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  omega

end Abstract

/-- **Label count, output side.** Every inactive label has a zero coordinate on all relations
among the local output columns, is active in some direction of `W`, and the active second
factors are injective. Then `28 ≤ 2|L| + #inactive`. -/
theorem zorn_radical_label_count_C [CharP F 2] [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (W : Submodule F (Vec 8 F)) (hOut : ∀ i ∉ L, ∀ w ∈ W, dot (d.a i) w = 0)
    (x : Vec 8 F) (hxW : x ∈ W) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hRad : ∀ w ∈ W, zornPolar x w = 0)
    (p q : Vec 8 F) (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q ≠ 0)
    (hJ : ∀ i : L, dot (d.a i.1) x = 0 →
      (∀ u ∈ LinearMap.ker (conicTermOutput d L), u i = 0) ∧ ∃ w ∈ W, dot (d.a i.1) w ≠ 0)
    (hInj : Function.Injective
      (termDiagonal (fun i : L => dot (d.a i.1) x) ∘ₗ conicTermInput d L)) :
    28 ≤ 2 * L.card + (Finset.univ.filter (fun i : L => dot (d.a i.1) x = 0)).card := by
  set B := conicTermInput d L
  set C := conicTermOutput d L
  set a : L → F := fun i => dot (d.a i.1) x
  have hFac : ∀ y ∈ W, ∀ v, C (termDiagonal (fun i : L => dot (d.a i.1) y) (B v)) = zorn y v :=
    fun y hy v => zorn_local_slice_apply d L y (fun i hi => hOut i hi y hy) v
  obtain ⟨y, hyW, hyN⟩ := exists_regular_of_polar_ne_zero hp hq hpq
  obtain ⟨hB, hC⟩ := zorn_local_maps_bijective d L y (fun i hi => hOut i hi y hyW) hyN
  have hPol := zorn_radical_schur_rank_bound d L W hOut x hxW hx0 hRad p q hp hq hpq
    (fun i hi => Or.inr (hJ i hi).1)
  change finrank F (LinearMap.range (schurLead B C a _)) ≤
    2 * finrank F (LinearMap.range (schurComparison B C a)) at hPol
  show 28 ≤ 2 * L.card + (Finset.univ.filter (fun i : L => a i = 0)).card
  have hSlice : LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) = LinearMap.range (zornLeft x) := by
    congr 1
    apply LinearMap.ext
    intro v
    exact hFac x hxW v
  have hKerSlice : LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B) = LinearMap.ker (zornLeft x) := by
    congr 1
    apply LinearMap.ext
    intro v
    exact hFac x hxW v
  have hxc : zornConjugate x ≠ 0 := zornConjugate_ne_zero' hx
  have hxc0 : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, hx0]
  -- inactive labels vanish on the kernel of the base slice
  have hVan : ∀ j, a j = 0 → ∀ v ∈ LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B), B v j = 0 := by
    intro j hj v hv
    rw [hKerSlice, zornLeft_ker_eq_range_conjugate hx hx0] at hv
    obtain ⟨z, rfl⟩ := hv
    obtain ⟨hC0, w, hwW, hw⟩ := hJ j hj
    have e := zorn_reverse_polarized_composition x w z
    rw [hRad w hwW, zero_smul] at e
    set u := termDiagonal (fun i : L => dot (d.a i.1) w) (B (zornLeft (zornConjugate x) z)) +
      termDiagonal a (B (zorn (zornConjugate w) z))
    have hu : u ∈ LinearMap.ker C := by
      rw [LinearMap.mem_ker, map_add, hFac w hwW, hFac x hxW]
      change zorn w (zorn (zornConjugate x) z) + zorn x (zorn (zornConjugate w) z) = 0
      rw [add_comm]
      exact e
    have huj := hC0 u hu
    change dot (d.a j.1) w * B (zornLeft (zornConjugate x) z) j +
      a j * B (zorn (zornConjugate w) z) j = 0 at huj
    rw [hj, zero_mul, add_zero] at huj
    exact (mul_eq_zero.mp huj).resolve_left hw
  have hKer1 := completed_slice_kernel_ge_of_vanishing B C a hVan
  rw [hKerSlice] at hKer1
  have hKx : finrank F (LinearMap.ker (zornLeft x)) = 4 := by
    have h := (zornLeft x).finrank_range_add_finrank_ker
    rw [zornLeft_four_at_null hx hx0, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hComp := schur_comparison_rank_add_le B C a hB (fun j hj => Or.inr (hJ j hj).1)
  have hKerC : finrank F (LinearMap.ker C) + 8 = L.card := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at h
    omega
  -- the leading numerator
  have hLead := schur_lead_rank_ge' B C a (zornLeft (zornConjugate x))
  have hKerDB : finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hInj, finrank_bot]
  have hAct := finrank_range_active_columns_ge C a
  rw [LinearMap.range_eq_top.mpr hC, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hAct
  -- `G0 ∘ C ∘ D` has rank at least `dim range (C ∘ D) - 4`
  have hG0 : finrank F (LinearMap.range (C ∘ₗ termDiagonal a)) ≤
      finrank F (LinearMap.range (zornLeft (zornConjugate x) ∘ₗ C ∘ₗ termDiagonal a)) + 4 := by
    set V := LinearMap.range (C ∘ₗ termDiagonal a)
    let g := (zornLeft (zornConjugate x)).domRestrict V
    have h1 := g.finrank_range_add_finrank_ker
    have h2 : LinearMap.range g = LinearMap.range (zornLeft (zornConjugate x) ∘ₗ C ∘ₗ
        termDiagonal a) := by
      rw [LinearMap.range_domRestrict, LinearMap.range_comp]
    have h3 : finrank F (LinearMap.ker g) ≤ 4 := by
      have hk : finrank F (LinearMap.ker (zornLeft (zornConjugate x))) = 4 := by
        have h := (zornLeft (zornConjugate x)).finrank_range_add_finrank_ker
        rw [zornLeft_four_at_null hxc hxc0, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin] at h
        omega
      rw [← hk]
      let e : LinearMap.ker g →ₗ[F] LinearMap.ker (zornLeft (zornConjugate x)) :=
        LinearMap.codRestrict _ (V.subtype ∘ₗ (LinearMap.ker g).subtype)
          (fun y => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2))
      apply LinearMap.finrank_le_finrank_of_injective (f := e)
      intro y y' h
      have h' := congrArg Subtype.val h
      exact Subtype.val_injective (Subtype.val_injective h')
    rw [← h2]
    omega
  have hcomp : LinearMap.range (zornLeft (zornConjugate x) ∘ₗ C ∘ₗ termDiagonal a) =
      LinearMap.range ((zornLeft (zornConjugate x) ∘ₗ C) ∘ₗ termDiagonal a) := rfl
  omega

end OctonionRank
