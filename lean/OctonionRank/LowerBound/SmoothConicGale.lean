import OctonionRank.LowerBound.GaleCompression
import OctonionRank.LowerBound.SmoothConicSecants

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

def conicTermInput (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) : Vec 8 F →ₗ[F] (L → F) :=
  LinearMap.pi fun i => dotLinear (d.b i.1)

noncomputable def conicTermOutput (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) : (L → F) →ₗ[F] Vec 8 F :=
  (Pi.basisFun F L).constr F fun i => d.c i.1

theorem conicTermOutput_apply (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (t : L → F) :
    conicTermOutput d L t = ∑ i : L, t i • d.c i.1 := by
  classical
  simp [conicTermOutput]

def termDiagonal {ι : Type*} (a : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := a i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; change a i * (c * x i) = c * (a i * x i); ring

def termProjection {ι : Type*} (A : Finset ι) : (ι → F) →ₗ[F] (A → F) :=
  LinearMap.pi fun i => LinearMap.proj i.1

noncomputable def termEmbedding {ι : Type*} (A : Finset ι) : (A → F) →ₗ[F] (ι → F) := by
  classical
  exact {
    toFun x i := if hi : i ∈ A then x ⟨i,hi⟩ else 0
    map_add' x y := by funext i; by_cases hi : i ∈ A <;> simp [hi]
    map_smul' c x := by funext i; by_cases hi : i ∈ A <;> simp [hi]
  }

theorem termEmbedding_apply {ι : Type*} (A : Finset ι) (v : A → F) (i : ι)
    [Decidable (i ∈ A)] :
    termEmbedding A v i = if h : i ∈ A then v ⟨i,h⟩ else 0 := by
  classical
  by_cases h : i ∈ A <;> simp [termEmbedding,h]

def termDiagonalEquiv {ι : Type*} (a : ι → F) (h : ∀ i, a i ≠ 0) : (ι → F) ≃ₗ[F] (ι → F) where
  toLinearMap := termDiagonal a
  invFun x i := (a i)⁻¹ * x i
  left_inv x := by
    funext i
    change (a i)⁻¹ * (a i * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ (h i), one_mul]
  right_inv x := by
    funext i
    change a i * ((a i)⁻¹ * x i) = x i
    rw [← mul_assoc, mul_inv_cancel₀ (h i), one_mul]

theorem conic_local_factorization (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x : Vec 8 F) (hL : ∀ i ∉ L, dot (d.a i) x = 0) :
    (conicTermOutput d L).comp
      ((termDiagonal (fun i : L => dot (d.a i.1) x)).comp (conicTermInput d L)) = zornLeft x := by
  classical
  apply LinearMap.ext
  intro y
  change conicTermOutput d L (fun i : L => dot (d.a i.1) x * dot (d.b i.1) y) = zorn x y
  rw [conicTermOutput_apply, ← eval_zornTensor, d.eval_eq]
  funext o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort L (fun i => dot (d.a i) x * dot (d.b i) y * d.c i o)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [hL i hi]

theorem term_diagonal_root_data {ι : Type*} (a b : ι → F)
    (A : Finset ι) (hA : ∀ i, i ∈ A ↔ a i = 0)
    (hB : ∀ i ∈ A, b i ≠ 0) :
    let J := termEmbedding (F := F) A
    let P := termProjection (F := F) A
    let D₀ := termDiagonal a
    let D₁ := termDiagonal b
    let Δ := termDiagonalEquiv (fun i : A => b i.1) (fun i => hB i.1 i.2)
    (∀ u, P (J u) = u) ∧ D₀.ker = J.range ∧ (∀ x, P (D₀ x) = 0) ∧
      ∀ u, D₁ (J u) = J (Δ u) := by
  classical
  dsimp only
  have hEmbedding (u : A → F) (i : ι) :
      termEmbedding A u i = if hi : i ∈ A then u ⟨i,hi⟩ else 0 := rfl
  constructor
  · intro u
    funext i
    change termEmbedding A u i.1 = u i
    rw [hEmbedding,dite_eq_left i.2]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨termProjection A x, ?_⟩
      funext i
      rw [hEmbedding]
      by_cases hi : i ∈ A
      · rw [dite_eq_left hi]
        rfl
      · rw [dite_eq_right hi]
        have he : a i * x i = 0 := congrFun (LinearMap.mem_ker.mp hx) i
        exact ((mul_eq_zero.mp he).resolve_left (fun h => hi ((hA i).mpr h))).symm
    · rintro ⟨u,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change a i * termEmbedding A u i = 0
      rw [hEmbedding]
      by_cases hi : i ∈ A
      · rw [dite_eq_left hi,(hA i).mp hi,zero_mul]
      · rw [dite_eq_right hi,mul_zero]
  · intro x
    funext i
    change a i.1 * x i.1 = 0
    rw [(hA i.1).mp i.2, zero_mul]
  · intro u
    funext i
    change b i * termEmbedding A u i =
      termEmbedding A (termDiagonalEquiv (fun j : A => b j.1) (fun j => hB j.1 j.2) u) i
    rw [hEmbedding,hEmbedding]
    by_cases hi : i ∈ A <;> simp [hi,termDiagonalEquiv,termDiagonal]

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_simple_conic_root_gale_image
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    let B := conicTermInput d L
    let C := conicTermOutput d L
    let J := termEmbedding (F := F) A
    let P := termProjection (F := F) A
    let Δ := termDiagonal (fun i : A => dot (d.a i.1.1) z)
    (B.range.comap J).map Δ = C.ker.map P := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  let x := zornConicParameter p q z t
  let D₀ := termDiagonal (fun i : L => dot (d.a i.1) x)
  let D₁ := termDiagonal (fun i : L => dot (d.a i.1) z)
  have hZero (i : L) : i ∈ A ↔ dot (d.a i.1) x = 0 := by simp [A,x,conicZeroLabels]
  have hNonzero (i : L) (_ : i ∈ A) : dot (d.a i.1) z ≠ 0 :=
    zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE hEzero
      i.1 (Finset.mem_sdiff.mp i.2).2
  let Δ := termDiagonalEquiv (fun i : A => dot (d.a i.1.1) z) (fun i => hNonzero i.1 i.2)
  obtain ⟨hPJ,hker,hPD,hDZ⟩ := term_diagonal_root_data
    (fun i : L => dot (d.a i.1) x) (fun i : L => dot (d.a i.1) z) A hZero hNonzero
  have hPL (i : Fin 18) (hi : i ∉ L) : i ∈ E := by simpa [L] using hi
  have h₀ : C.comp (D₀.comp B) = zornLeft x := by
    apply conic_local_factorization
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hEzero i (hPL i hi)
    change dot (d.a i) (zornConicParameter p q z t) = 0
    cases t with
    | none => exact h1
    | some t => rw [dot_conic_parameter_some,h1,h2,h3]; simp
  have h₁ : C.comp (D₁.comp B) = zornLeft z :=
    conic_local_factorization d L z (fun i hi => (hEzero i (hPL i hi)).2.2)
  have hz0 : zornNorm z ≠ 0 := by simp [hz]
  have hInj : Function.Injective B := by
    intro u v h
    apply (zornLeftEquiv z hz0).injective
    exact LinearMap.congr_fun h₁ u |>.symm.trans
      ((congrArg (fun y => C (D₁ y)) h).trans (LinearMap.congr_fun h₁ v))
  have hSurj : Function.Surjective C := by
    intro out
    obtain ⟨v,hv⟩ := (zornLeftEquiv z hz0).surjective out
    exact ⟨D₁ (B v),(LinearMap.congr_fun h₁ v).trans hv⟩
  have hCard : Fintype.card L = 12 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hE]
  have hDimC : finrank F C.ker = 4 := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Module.finrank_fintype_fun_eq_card,hCard] at h
    omega
  have hParam := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 t
  have hDimX : finrank F (zornLeft x).ker = 4 := by
    have h := (zornLeft x).finrank_range_add_finrank_ker
    rw [zornLeft_four_at_null hParam.1 hParam.2.1, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    omega
  change (B.range.comap J).map Δ.toLinearMap = C.ker.map P
  apply gale_simple_root_image_eq B C D₀ D₁ J P Δ hInj hPJ hker hPD hDZ
  · intro y hy
    rw [h₀]
    have hy' : zorn x y = 0 := (LinearMap.congr_fun h₀ y).symm.trans hy
    have hd := zorn_smooth_conic_derivative_in_image p q z hp hq hpq hpz hqz hz t y hy'
    change (C.comp (D₁.comp B)) y ∈ (zornLeft x).range
    rwa [h₁]
  · rw [h₀,hDimX,hDimC]

theorem zorn_conic_gale_rows_nonzero
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18))
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (i : ↥(Finset.univ \ E)) :
    (Pi.single i 1 : ↥(Finset.univ \ E) → F) ∉ (conicTermInput d (Finset.univ \ E)).range ∧
      ∃ w ∈ (conicTermOutput d (Finset.univ \ E)).ker, w i ≠ 0 := by
  classical
  let L := Finset.univ \ E
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let H (x : Vec 8 F) := termDiagonal (fun i : L => dot (d.a i.1) x)
  have hFactor (x : Vec 8 F) (hx : ∀ j ∈ E, dot (d.a j) x = 0) :
      C.comp ((H x).comp B) = zornLeft x := by
    apply conic_local_factorization
    intro j hj
    exact hx j (by simpa [L] using hj)
  have hFp := hFactor p (fun j hj => (hEzero j hj).1)
  have hFq := hFactor q (fun j hj => (hEzero j hj).2.1)
  have hFz := hFactor z (fun j hj => (hEzero j hj).2.2)
  have hCsingle (j : L) : C (Pi.single j 1) = d.c j.1 := by
    rw [show C = conicTermOutput d L from rfl, conicTermOutput_apply]
    simp [Pi.single_apply,ite_smul]
  constructor
  · rintro ⟨y,hy⟩
    have hy0 : y ≠ 0 := by
      intro h
      rw [h,map_zero] at hy
      have he := congrFun hy i
      simp at he
    have hOne (x : Vec 8 F) (hx : C.comp ((H x).comp B) = zornLeft x) :
        zorn x y = dot (d.a i.1) x • d.c i.1 := by
      have he := (LinearMap.congr_fun hx y).symm
      change zorn x y = C ((H x) (B y)) at he
      rw [he,hy]
      have hDiag : H x (Pi.single i 1) = dot (d.a i.1) x • Pi.single i 1 := by
        funext j
        change dot (d.a j.1) x * (Pi.single i 1 : L → F) j =
          dot (d.a i.1) x * (Pi.single i 1 : L → F) j
        by_cases hj : j = i
        · rw [hj]
        · simp [hj]
      rw [hDiag,map_smul,hCsingle]
    exact zorn_spin_right_contractions_not_on_one_line p q z hp hq hpq hpz hqz hz hy0 _ _ _ _
      (hOne p hFp) (hOne q hFq) (hOne z hFz)
  · by_contra! h
    have hCsurj : Function.Surjective C := by
      have hz0 : zornNorm z ≠ 0 := by simp [hz]
      intro y
      obtain ⟨x,hx⟩ := (zornLeftEquiv z hz0).surjective y
      exact ⟨H z (B x),(LinearMap.congr_fun hFz x).trans hx⟩
    have hMember : LinearMap.proj i ∈ C.ker.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      exact h
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective C hCsurj] at hMember
    obtain ⟨γ,hγ⟩ := hMember
    have hγ0 : γ ≠ 0 := by
      intro hzero
      have he := LinearMap.congr_fun hγ (Pi.single i 1)
      change γ (C (Pi.single i 1)) = (Pi.single i 1 : L → F) i at he
      simp [hzero] at he
    have hOne (x : Vec 8 F) (hx : C.comp ((H x).comp B) = zornLeft x) :
        γ.comp (zornLeft x) = dot (d.a i.1) x • dotLinear (d.b i.1) := by
      apply LinearMap.ext
      intro y
      change γ (zornLeft x y) = _
      rw [← hx]
      change γ (C (H x (B y))) = dot (d.a i.1) x * dot (d.b i.1) y
      exact LinearMap.congr_fun hγ (H x (B y))
    exact zorn_spin_output_contractions_not_on_one_line p q z hp hq hpq hpz hqz hz γ _ hγ0 _ _ _
      (hOne p hFp) (hOne q hFq) (hOne z hFz)

theorem zorn_conic_root_ne_one
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    (conicZeroLabels d E p q z t).card ≠ 1 := by
  classical
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  let Δ := termDiagonal (fun i : A => dot (d.a i.1.1) z)
  intro h1
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
  have hi' : i ∈ A := by change i ∈ conicZeroLabels d E p q z t; simp [hi]
  obtain ⟨hnB,w,hw,hw0⟩ := zorn_conic_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero i
  have hG : (B.range.comap J).map Δ = C.ker.map P :=
    zorn_simple_conic_root_gale_image d p q z hp hq hpq hpz hqz hz E hE hEzero t
  have hMem : P w ∈ (B.range.comap J).map Δ := by rw [hG]; exact ⟨w,hw,rfl⟩
  obtain ⟨v,hv,hvw⟩ := hMem
  have hval : dot (d.a i.1) z * v ⟨i,hi'⟩ = w i := congrFun hvw ⟨i,hi'⟩
  have hv0 : v ⟨i,hi'⟩ ≠ 0 := fun h => hw0 (by rw [h,mul_zero] at hval; exact hval.symm)
  have hJ : J v = v ⟨i,hi'⟩ • (Pi.single i 1 : L → F) := by
    funext j
    change termEmbedding A v j = (v ⟨i,hi'⟩ • (Pi.single i 1 : L → F)) j
    rw [termEmbedding_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rw [dite_eq_left hi']
      simp
    · have hn : j ∉ A := by simpa [A,hi] using hj
      rw [dite_eq_right hn]
      simp [hj]
  change J v ∈ B.range at hv
  rw [hJ] at hv
  apply hnB
  have he := B.range.smul_mem (v ⟨i,hi'⟩)⁻¹ hv
  rwa [smul_smul,inv_mul_cancel₀ hv0,one_smul] at he

theorem zorn_conic_root_degrees
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNoFirst : ∀ a : Vec 8 F, a ≠ 0 → zornNorm a = 0 →
      (activeLabels d a).card ≠ 5 ∧ (activeLabels d a).card ≠ 6 ∧
        (activeLabels d a).card ≠ 7)
    (t : Option F) (ht : (conicZeroLabels d E p q z t).Nonempty) :
    let n := (conicZeroLabels d E p q z t).card
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 := by
  dsimp only
  let x := zornConicParameter p q z t
  have hX := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 t
  have h4 := zorn_nonzero_first_active_card_lower d hX.1
  obtain ⟨h5,h6,h7⟩ := hNoFirst x hX.1 hX.2.1
  have hCount := conic_active_count_eq d E p q z hEzero t
  rw [hE] at hCount
  have h1 := zorn_conic_root_ne_one d p q z hp hq hpq hpz hqz hz E hE hEzero t
  have hPos := Finset.card_pos.mpr ht
  change (activeLabels d x).card = 12 - (conicZeroLabels d E p q z t).card at hCount
  change 4 ≤ (activeLabels d x).card at h4
  omega

end OctonionRank
