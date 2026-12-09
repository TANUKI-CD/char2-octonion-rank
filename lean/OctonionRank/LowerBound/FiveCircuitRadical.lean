import OctonionRank.LowerBound.FiveCircuitSchurRanks

/-! The polarized Schur inequality for actual Zorn slices at a null radical input.

The labels in `L` are the only ones active on the first-input subspace `W`. The input `x`
is null and orthogonal to `W` for the polar form. The adjugate is conjugate left
multiplication, with scalar the norm. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- The local first-mode weights on a subspace. -/
def localWeights (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (W : Submodule F (Vec 8 F)) : W →ₗ[F] (L → F) :=
  LinearMap.pi fun i => (dotLinear (d.a i.1)).comp W.subtype

/-- Conjugate left multiplication as a linear function of its first argument. -/
def zornConjLeft : Vec 8 F →ₗ[F] (Vec 8 F →ₗ[F] Vec 8 F) where
  toFun w := zornLeft (zornConjugate w)
  map_add' w w' := by
    apply LinearMap.ext; intro v; funext i
    change zorn (zornConjugate (w + w')) v i =
      zorn (zornConjugate w) v i + zorn (zornConjugate w') v i
    fin_cases i <;> simp [zorn, zornConjugate] <;> ring
  map_smul' c w := by
    apply LinearMap.ext; intro v; funext i
    change zorn (zornConjugate (c • w)) v i = c * zorn (zornConjugate w) v i
    fin_cases i <;> simp [zorn, zornConjugate] <;> ring

theorem zorn_local_slice_apply (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (y : Vec 8 F) (hy : ∀ i ∉ L, dot (d.a i) y = 0) (v : Vec 8 F) :
    conicTermOutput d L (termDiagonal (fun i : L => dot (d.a i.1) y) (conicTermInput d L v)) =
      zorn y v :=
  LinearMap.congr_fun (conic_local_factorization d L y hy) v

/-- **Schur inequality for an actual Zorn slice.** -/
theorem zorn_radical_schur_rank_bound [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (W : Submodule F (Vec 8 F)) (hOut : ∀ i ∉ L, ∀ w ∈ W, dot (d.a i) w = 0)
    (x : Vec 8 F) (hxW : x ∈ W) (hx0 : zornNorm x = 0) (hRad : ∀ w ∈ W, zornPolar x w = 0)
    (p q : Vec 8 F) (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q ≠ 0)
    (hJ : ∀ i : L, dot (d.a i.1) x = 0 →
      ((∃ y, conicTermInput d L y = Pi.single i 1) ∧ ∃ w ∈ W, dot (d.a i.1) w ≠ 0) ∨
        ∀ u ∈ LinearMap.ker (conicTermOutput d L), u i = 0) :
    finrank F (LinearMap.range (schurLead (conicTermInput d L) (conicTermOutput d L)
        (fun i : L => dot (d.a i.1) x) (zornLeft (zornConjugate x)))) ≤
      2 * finrank F (LinearMap.range (schurComparison (conicTermInput d L) (conicTermOutput d L)
        (fun i : L => dot (d.a i.1) x))) := by
  set B := conicTermInput d L
  set C := conicTermOutput d L
  have hFac : ∀ y ∈ W, ∀ v, C (termDiagonal (fun i : L => dot (d.a i.1) y) (B v)) = zorn y v :=
    fun y hy v => zorn_local_slice_apply d L y (fun i hi => hOut i hi y hy) v
  have hFacW : ∀ (w : W) v, C (termDiagonal (localWeights d L W w) (B v)) = zorn w v :=
    fun w v => hFac w w.2 v
  refine schur_polarized_rank_bound B C _ (localWeights d L W) (zornLeft (zornConjugate x))
    (zornConjLeft ∘ₗ W.subtype) (fun _ => 0) (fun w => zornNorm (w : Vec 8 F)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ⟨p, hp⟩ ⟨q, hq⟩ ?_
  · intro z
    rw [hFac x hxW]
    change zorn x (zorn (zornConjugate x) z) = 0
    rw [zorn_left_conjugate, hx0, zero_smul]
  · intro y
    rw [hFac x hxW]
    change zorn (zornConjugate x) (zorn x y) = 0
    rw [zorn_conjugate_left, hx0, zero_smul]
  · intro w z
    rw [hFac x hxW, hFacW]
    change zorn x (zorn (zornConjugate w) z) + zorn w (zorn (zornConjugate x) z) = 0
    rw [zorn_reverse_polarized_composition, hRad w w.2, zero_smul]
  · intro w y
    rw [hFac x hxW, hFacW]
    change zorn (zornConjugate w) (zorn x y) + zorn (zornConjugate x) (zorn w y) = 0
    rw [zorn_polarized_composition, zornPolar_symm, hRad w w.2, zero_smul]
  · intro w z
    rw [hFacW]
    change C (termDiagonal _ (B 0)) + zorn w (zorn (zornConjugate w) z) = _
    rw [map_zero, map_zero, map_zero, zero_add, zorn_left_conjugate]
  · intro w y
    rw [hFacW]
    change (0 : Vec 8 F) + zorn (zornConjugate w) (zorn w y) = _
    rw [zero_add, zorn_conjugate_left]
  · intro i hi
    rcases hJ i hi with ⟨hy, w, hw, hw'⟩ | h
    · exact Or.inl ⟨hy, ⟨w, hw⟩, hw'⟩
    · exact Or.inr h
  · change zornNorm (p + q) - zornNorm p - zornNorm q ≠ 0
    rw [zornNorm_polar]
    exact hpq

/-- A subspace with nonzero polar form contains a regular vector. -/
theorem exists_regular_of_polar_ne_zero {W : Submodule F (Vec 8 F)} {p q : Vec 8 F}
    (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q ≠ 0) :
    ∃ y ∈ W, zornNorm y ≠ 0 := by
  by_contra! h
  apply hpq
  rw [← zornNorm_polar, h _ (W.add_mem hp hq), h p hp, h q hq]
  ring

/-- At a regular input the local coefficient maps are injective and surjective. -/
theorem zorn_local_maps_bijective (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (y : Vec 8 F) (hy : ∀ i ∉ L, dot (d.a i) y = 0)
    (hN : zornNorm y ≠ 0) :
    Function.Injective (conicTermInput d L) ∧ Function.Surjective (conicTermOutput d L) := by
  constructor
  · intro u v h
    apply (zornLeftEquiv y hN).injective
    change zorn y u = zorn y v
    rw [← zorn_local_slice_apply d L y hy, ← zorn_local_slice_apply d L y hy, h]
  · intro v
    obtain ⟨u, hu⟩ := (zornLeftEquiv y hN).surjective v
    exact ⟨_, (zorn_local_slice_apply d L y hy u).trans hu⟩

theorem zornConjugate_ne_zero' {x : Vec 8 F} (hx : x ≠ 0) : zornConjugate x ≠ 0 := by
  intro h
  apply hx
  have := congrArg zornConjugate h
  rw [zornConjugate_involutive] at this
  rw [this]
  funext i
  fin_cases i <;> simp [zornConjugate]

/-- **Label count at a null radical input.** The inactive labels must have opposing inputs
supported on them, the active output columns must span, and some direction must activate each
inactive label. Then `28 ≤ 2|L| + #inactive`. With no inactive label this is `|L| ≥ 14`. -/
theorem zorn_radical_label_count [CharP F 2] [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (W : Submodule F (Vec 8 F)) (hOut : ∀ i ∉ L, ∀ w ∈ W, dot (d.a i) w = 0)
    (x : Vec 8 F) (hxW : x ∈ W) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hRad : ∀ w ∈ W, zornPolar x w = 0)
    (p q : Vec 8 F) (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q ≠ 0)
    (hJ : ∀ i : L, dot (d.a i.1) x = 0 →
      (∃ y, conicTermInput d L y = Pi.single i 1) ∧ ∃ w ∈ W, dot (d.a i.1) w ≠ 0)
    (hAct : Function.Surjective
      (conicTermOutput d L ∘ₗ termDiagonal (fun i : L => dot (d.a i.1) x))) :
    28 ≤ 2 * L.card + (Finset.univ.filter (fun i : L => dot (d.a i.1) x = 0)).card := by
  set B := conicTermInput d L
  set C := conicTermOutput d L
  set a : L → F := fun i => dot (d.a i.1) x
  have hFac : ∀ y ∈ W, ∀ v, C (termDiagonal (fun i : L => dot (d.a i.1) y) (B v)) = zorn y v :=
    fun y hy v => zorn_local_slice_apply d L y (fun i hi => hOut i hi y hy) v
  obtain ⟨y, hyW, hyN⟩ := exists_regular_of_polar_ne_zero hp hq hpq
  obtain ⟨hB, hC⟩ := zorn_local_maps_bijective d L y (fun i hi => hOut i hi y hyW) hyN
  have hPol := zorn_radical_schur_rank_bound d L W hOut x hxW hx0 hRad p q hp hq hpq
    (fun i hi => Or.inl (hJ i hi))
  change finrank F (LinearMap.range (schurLead B C a _)) ≤
    2 * finrank F (LinearMap.range (schurComparison B C a)) at hPol
  show 28 ≤ 2 * L.card + (Finset.univ.filter (fun i : L => a i = 0)).card
  -- the leading numerator
  have hLead := schur_lead_rank_ge B C a (zornLeft (zornConjugate x)) hAct
  have hG0 : finrank F (LinearMap.range (zornLeft (zornConjugate x))) = 4 :=
    zornLeft_four_at_null (zornConjugate_ne_zero' hx) (by rw [zornNorm_conjugate, hx0])
  have hKerDB := finrank_ker_diagonal_comp_le B a hB
  -- the comparison
  have hSlice : LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) = LinearMap.range (zornLeft x) := by
    congr 1
    apply LinearMap.ext
    intro v
    exact hFac x hxW v
  have hCol : ∀ j, a j = 0 → C (Pi.single j 1) ∈ LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) := by
    intro j hj
    obtain ⟨⟨yj, hyj⟩, w, hwW, hw⟩ := hJ j hj
    have hK := zornLeft_ker_eq_range_conjugate (zornConjugate_ne_zero' hx)
      (by rw [zornNorm_conjugate, hx0])
    rw [zornConjugate_involutive] at hK
    rw [hSlice, ← hK]
    have e := zorn_polarized_composition w x yj
    rw [zornPolar_symm, hRad w hwW, zero_smul] at e
    have e1 : zorn x yj = 0 := by
      rw [← hFac x hxW, hyj, termDiagonal_single]
      change C ((a j) • _) = 0
      rw [hj, zero_smul, map_zero]
    have e2 : zorn w yj = dot (d.a j.1) w • C (Pi.single j 1) := by
      rw [← hFac w hwW, hyj, termDiagonal_single, map_smul]
    rw [e1, zorn_zero_right, zero_add, e2, zorn_smul_right] at e
    rw [LinearMap.mem_ker]
    exact (smul_eq_zero.mp e).resolve_left hw
  have hKer1 := completed_slice_kernel_ge_of_columns B C a hCol
  rw [hSlice, zornLeft_four_at_null hx hx0] at hKer1
  have hComp := schur_comparison_rank_add_le B C a hB
    (fun j hj => Or.inl (by obtain ⟨⟨yj, hyj⟩, _⟩ := hJ j hj; exact ⟨yj, hyj⟩))
  have hKerC : finrank F (LinearMap.ker C) + 8 = L.card := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at h
    omega
  have h8 : finrank F (Vec 8 F) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [h8] at hKer1
  rw [hG0] at hLead
  omega

end OctonionRank
