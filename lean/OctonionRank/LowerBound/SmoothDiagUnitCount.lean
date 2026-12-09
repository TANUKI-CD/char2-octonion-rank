import OctonionRank.LowerBound.PolyMatMult
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! A root count for the Cramer curve of a `3 × 4` linear pencil (`smooth_polar_pair_exclusion`,
section "The unit multiplier"). The Cramer vector `v(s)` of the pencil has the four components
`det [P(s); e_j]`. A kernel point `x` of `P(w)` is proportional to `v(w)`, so for rank-one kernel
points (`x₀ x₃ = x₁ x₂`) the polynomial `f = v₀ v₃ - v₁ v₂` of degree at most six vanishes, with
multiplicity at least the number of kernel points at each parameter. -/

namespace OctonionRank

open Polynomial Module Matrix

variable {F : Type*} [Field F]

/-- The `4 × 4` matrix with rows `R 0, R 1, R 2, y`. -/
def rowMat {K : Type*} (R : Fin 3 → Fin 4 → K) (y : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![R 0, R 1, R 2, y]

theorem rowMat_eq_update {K : Type*} [Zero K] (R : Fin 3 → Fin 4 → K) (y : Fin 4 → K) :
    rowMat R y = (rowMat R 0).updateRow 3 y := by
  ext i k; fin_cases i <;> simp [rowMat, updateRow_apply]

theorem det_rowMat_lin {K : Type*} [CommRing K] (R : Fin 3 → Fin 4 → K) (a b : K)
    (y y' : Fin 4 → K) :
    (rowMat R (a • y + b • y')).det = a * (rowMat R y).det + b * (rowMat R y').det := by
  rw [rowMat_eq_update, det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    ← rowMat_eq_update, ← rowMat_eq_update]

/-- Cramer: a nonzero kernel vector of the three rows is proportional to the Cramer vector. -/
theorem cramer_wedge (R : Fin 3 → Fin 4 → F) (x : Fin 4 → F) (hx : x ≠ 0)
    (hR : ∀ i, R i ⬝ᵥ x = 0) (i j : Fin 4) :
    x j * (rowMat R (Pi.single i 1)).det = x i * (rowMat R (Pi.single j 1)).det := by
  have hlin := det_rowMat_lin R (x j) (-x i) (Pi.single i 1) (Pi.single j 1)
  have hz : (rowMat R (x j • Pi.single i 1 + (-x i) • Pi.single j 1)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hx, ?_⟩
    ext r; fin_cases r
    · simpa [rowMat, mulVec] using hR 0
    · simpa [rowMat, mulVec] using hR 1
    · simpa [rowMat, mulVec] using hR 2
    · show (x j • Pi.single i 1 + (-x i) • Pi.single j 1) ⬝ᵥ x = 0
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
      simp only [smul_eq_mul]; ring
  rw [hz] at hlin
  linear_combination -hlin

/-- Row-wise degree bound for a determinant. -/
theorem natDegree_det_le_rows {n : ℕ} (B : Matrix (Fin n) (Fin n) F[X]) (d : Fin n → ℕ)
    (h : ∀ i k, (B i k).natDegree ≤ d i) : B.det.natDegree ≤ ∑ i, d i := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (B (σ i) i).natDegree ≤ ∑ i, d (σ i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ i, d i := Equiv.sum_comp σ d

/-- The Cramer components of a pencil. -/
noncomputable def cramerDet (P : Fin 3 → Fin 4 → F[X]) (j : Fin 4) : F[X] :=
  (rowMat P (Pi.single j 1)).det

/-- The rank-one polynomial of the Cramer vector. -/
noncomputable def cramerRank (P : Fin 3 → Fin 4 → F[X]) : F[X] :=
  cramerDet P 0 * cramerDet P 3 - cramerDet P 1 * cramerDet P 2

theorem rowMat_map {K L : Type*} (f : K → L) (R : Fin 3 → Fin 4 → K) (y : Fin 4 → K) :
    (rowMat R y).map f = rowMat (fun i k => f (R i k)) (fun k => f (y k)) := by
  ext i k; fin_cases i <;> rfl

theorem eval_single (w : F) (j : Fin 4) :
    (fun k => eval w ((Pi.single j (1 : F[X]) : Fin 4 → F[X]) k)) = Pi.single j 1 := by
  funext k; by_cases h : k = j
  · subst h; simp
  · simp [h]

theorem eval_cramerDet (P : Fin 3 → Fin 4 → F[X]) (j : Fin 4) (w : F) :
    eval w (cramerDet P j) = (rowMat (fun i k => eval w (P i k)) (Pi.single j 1)).det := by
  rw [cramerDet, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, rowMat_map]
  simp only [coe_evalRingHom]
  rw [eval_single]

theorem cramerDet_natDegree (P : Fin 3 → Fin 4 → F[X]) (hP : ∀ i k, (P i k).natDegree ≤ 1)
    (j : Fin 4) : (cramerDet P j).natDegree ≤ 3 := by
  have := natDegree_det_le_rows (rowMat P (Pi.single j 1)) ![1, 1, 1, 0] (by
    intro i k; fin_cases i
    · exact hP 0 k
    · exact hP 1 k
    · exact hP 2 k
    · simp only [rowMat, of_apply]
      by_cases h : k = j
      · subst h; simp
      · simp [h])
  simpa [cramerDet, Fin.sum_univ_four] using this

theorem cramerRank_natDegree (P : Fin 3 → Fin 4 → F[X]) (hP : ∀ i k, (P i k).natDegree ≤ 1) :
    (cramerRank P).natDegree ≤ 6 := by
  have h := cramerDet_natDegree P hP
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by linarith [h 0, h 3])
  · exact natDegree_mul_le.trans (by linarith [h 1, h 2])

/-- A rank-one kernel point is a root of the rank-one polynomial. -/
theorem cramerRank_root (P : Fin 3 → Fin 4 → F[X]) (w : F) (x : Fin 4 → F) (hx : x ≠ 0)
    (hk : ∀ i, (fun k => eval w (P i k)) ⬝ᵥ x = 0) (hd : x 0 * x 3 = x 1 * x 2) :
    eval w (cramerRank P) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  have hc := cramer_wedge _ x hx hk a
  simp only [cramerRank, eval_sub, eval_mul, eval_cramerDet]
  set v : Fin 4 → F := fun j => (rowMat (fun i k => eval w (P i k)) (Pi.single j 1)).det with hv
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  change v 0 * v 3 - v 1 * v 2 = 0
  change x 0 * v a = x a * v 0 at h0
  change x 1 * v a = x a * v 1 at h1
  change x 2 * v a = x a * v 2 at h2
  change x 3 * v a = x a * v 3 at h3
  have : x a ^ 2 * (v 0 * v 3 - v 1 * v 2) = 0 := by
    linear_combination (-(x a * v 3)) * h0 + (-(x 0 * v a)) * h3 + (x a * v 2) * h1 +
      (x 1 * v a) * h2 + v a ^ 2 * hd
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ha
  · exact h

/-- Several independent kernel points at one parameter give a multiple root. -/
theorem cramerDet_dvd (P : Fin 3 → Fin 4 → F[X]) (w : F) (U : Submodule F (Fin 4 → F))
    (hU : ∀ x ∈ U, ∀ i, (fun k => eval w (P i k)) ⬝ᵥ x = 0) (j : Fin 4) :
    (X - C w) ^ (finrank F U - 1) ∣ cramerDet P j := by
  let Kj : Submodule F (Fin 4 → F) := LinearMap.ker (LinearMap.proj j : (Fin 4 → F) →ₗ[F] F)
  have hK : 3 ≤ finrank F Kj := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj j : (Fin 4 → F) →ₗ[F] F)
    have h2 : finrank F (LinearMap.range (LinearMap.proj j : (Fin 4 → F) →ₗ[F] F)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (LinearMap.proj j : (Fin 4 → F) →ₗ[F] F))
      simpa using this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    change 3 ≤ finrank F (LinearMap.ker _)
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U Kj
  have hsup : finrank F ↥(U ⊔ Kj) ≤ 4 := by
    have := Submodule.finrank_le (U ⊔ Kj)
    simpa using this
  have hW : finrank F U - 1 ≤ finrank F ↥(U ⊓ Kj) := by omega
  have hle : U ⊓ Kj ≤ LinearMap.ker ((rowMat P (Pi.single j 1)).map (eval w)).mulVecLin := by
    intro x hx
    have hxU := (Submodule.mem_inf.mp hx).1
    have hxK : x j = 0 := (Submodule.mem_inf.mp hx).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, rowMat_map, eval_single]
    ext r; fin_cases r
    · simpa [rowMat, mulVec] using hU x hxU 0
    · simpa [rowMat, mulVec] using hU x hxU 1
    · simpa [rowMat, mulVec] using hU x hxU 2
    · simp [rowMat, mulVec, dotProduct, Pi.single_apply, hxK]
  exact (pow_dvd_pow _ hW).trans (pow_finrank_dvd_det_of_le_ker _ w _ hle)

/-- At most six rank-one kernel points of a nowhere-zero `3 × 4` linear pencil whose Cramer
rank-one polynomial is nonzero, when any four kernel vectors are independent. -/
theorem card_le_six_of_pencil {m : ℕ} (P : Fin 3 → Fin 4 → F[X])
    (hP : ∀ i k, (P i k).natDegree ≤ 1) (hf : cramerRank P ≠ 0)
    (x : Fin m → Fin 4 → F) (s : Fin m → F)
    (hk : ∀ t i, (fun k => eval (s t) (P i k)) ⬝ᵥ x t = 0)
    (hd : ∀ t, x t 0 * x t 3 = x t 1 * x t 2)
    (hind : ∀ S : Finset (Fin m), S.card ≤ 4 → LinearIndependent F (fun t : S => x t))
    (hnz : ∀ w, ∃ i k, eval w (P i k) ≠ 0) : m ≤ 6 := by
  classical
  let Z := Finset.univ.image s
  let S : F → Finset (Fin m) := fun w => Finset.univ.filter (fun t => s t = w)
  let U : F → Submodule F (Fin 4 → F) := fun w => Submodule.span F (Set.range (fun t : S w => x t))
  have hU : ∀ w, ∀ y ∈ U w, ∀ i, (fun k => eval w (P i k)) ⬝ᵥ y = 0 := by
    intro w y hy
    let A : Matrix (Fin 3) (Fin 4) F := Matrix.of fun i k => eval w (P i k)
    have hle : U w ≤ LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have hz : s t = w := (Finset.mem_filter.mp t.2).2
      change _ ∈ LinearMap.ker _
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; simpa [A, mulVec, hz] using hk t i
    have := hle hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    intro i; exact congrFun this i
  have hcard : ∀ w, (S w).card < 4 := by
    intro w
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hlt
    have hli := hind T hT.le
    let A : Matrix (Fin 3) (Fin 4) F := Matrix.of fun i k => eval w (P i k)
    let K := LinearMap.ker A.mulVecLin
    have hle : Submodule.span F (Set.range (fun t : T => x t)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have hz : s t = w := (Finset.mem_filter.mp (hTS t.2)).2
      change _ ∈ LinearMap.ker _
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; simpa [A, mulVec, hz] using hk t i
    have hfr : 4 ≤ finrank F K := by
      have h := Submodule.finrank_mono hle
      rwa [finrank_span_eq_card hli, Fintype.card_coe, hT] at h
    have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K)
      (by rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
    have hzero : A.mulVecLin = 0 := LinearMap.ker_eq_top.mp htop
    obtain ⟨i, k, hik⟩ := hnz w
    apply hik
    have h := congrFun (LinearMap.congr_fun hzero (Pi.single k 1)) i
    simpa [A, Matrix.mulVecLin_apply] using h
  have hdvd : ∀ w ∈ Z, (X - C w) ^ (S w).card ∣ cramerRank P := by
    intro w _
    have hfr : finrank F (U w) = (S w).card := by
      rw [finrank_span_eq_card (hind _ (hcard w).le), Fintype.card_coe]
    rcases Nat.lt_or_ge (S w).card 2 with h2 | h2
    · interval_cases hc : (S w).card
      · simp
      · rw [pow_one, dvd_iff_isRoot, IsRoot.def]
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc
        have htS : t ∈ S w := by rw [ht]; simp
        have hz : s t = w := (Finset.mem_filter.mp htS).2
        have hx : x t ≠ 0 := by
          have := (hind {t} (by simp)).ne_zero ⟨t, by simp⟩
          simpa using this
        apply cramerRank_root P w (x t) hx (fun i => by rw [← hz]; exact hk t i) (hd t)
    · have hj : ∀ j, (X - C w) ^ ((S w).card - 1) ∣ cramerDet P j := by
        intro j; rw [← hfr]; exact cramerDet_dvd P w (U w) (hU w) j
      have h03 := mul_dvd_mul (hj 0) (hj 3)
      have h12 := mul_dvd_mul (hj 1) (hj 2)
      rw [← pow_add] at h03 h12
      exact (pow_dvd_pow _ (by omega)).trans (dvd_sub h03 h12)
  have hprod : ∏ w ∈ Z, (X - C w) ^ (S w).card ∣ cramerRank P := by
    apply Finset.prod_dvd_of_coprime _ hdvd
    intro a _ b _ hab
    exact IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id hab)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hf
  rw [Polynomial.natDegree_prod _ _ (fun w _ => pow_ne_zero _ (X_sub_C_ne_zero w))] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  have hm : ∑ w ∈ Z, (S w).card = m := by
    rw [← Finset.card_eq_sum_card_image s Finset.univ]
    simp
  have := cramerRank_natDegree P hP
  omega

end OctonionRank
