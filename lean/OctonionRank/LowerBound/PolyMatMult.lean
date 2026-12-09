import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import OctonionRank.LowerBound.PolynomialMatrixOrder

namespace OctonionRank

open Polynomial Module
open scoped BigOperators

variable {F : Type*} [Field F]

/-- If every entry of column `j` is divisible by `p ^ m j`, then `p ^ (∑ m j)` divides the
determinant. -/
theorem pow_sum_dvd_det_of_column_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F[X]) (p : F[X]) (m : ι → ℕ) (h : ∀ i j, p ^ m j ∣ A i j) :
    p ^ (∑ j, m j) ∣ A.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => h (σ j) j)

/-- A subspace of the kernel of `B(w)` of dimension `d` forces `(X - w) ^ d ∣ det B`. -/
theorem pow_finrank_dvd_det_of_le_ker {n : ℕ} (B : Matrix (Fin n) (Fin n) F[X]) (w : F)
    (W : Submodule F (Fin n → F))
    (hW : W ≤ LinearMap.ker (B.map (Polynomial.eval w)).mulVecLin) :
    (X - C w) ^ Module.finrank F W ∣ B.det := by
  classical
  obtain ⟨b, I, J, -, -, hJ, -, hj⟩ := exists_basis_with_two_subspace_flags (ι := Fin n) W W
    le_rfl (Module.finrank_fintype_fun_eq_card F)
  let Q : Matrix (Fin n) (Fin n) F := fun i j => b j i
  have hQmul : Q.mulVec = b.equivFun.symm := by
    funext x i
    rw [Basis.equivFun_symm_apply]
    simp [Q, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hQ : Q.det ≠ 0 := by
    have h : Function.Injective Q.mulVec := hQmul.symm ▸ b.equivFun.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det (A := Q)).mp
      (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero
  let Q' : Matrix (Fin n) (Fin n) F[X] := fun i j => C (b j i)
  let mm : Fin n → ℕ := fun j => if j ∈ J then 1 else 0
  have hsum : (∑ j, mm j) = Module.finrank F W := by simp [mm, hJ]
  have hdiv := pow_sum_dvd_det_of_column_dvd (B * Q') (X - C w) mm (by
    intro i j
    by_cases hjJ : j ∈ J
    · simp only [mm, hjJ, ite_true, pow_one]
      rw [Polynomial.dvd_iff_isRoot]
      have hk : (B.map (Polynomial.eval w)).mulVec (b j) = 0 := by
        have h := hW (hj j hjJ)
        rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
      have h := congrFun hk i
      rw [Polynomial.IsRoot.def, Matrix.mul_apply, Polynomial.eval_finsetSum]
      simpa [Q', Matrix.mulVec, dotProduct] using h
    · simp [mm, hjJ])
  have hQ' : Q'.det = C Q.det := (RingHom.map_det C Q).symm
  rwa [hsum, Matrix.det_mul, hQ', (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hQ)).dvd_mul_right]
    at hdiv

/-- `d` independent kernel vectors of `B(w)`, indexed by any finite type, give
`(X - w) ^ d ∣ det B`. -/
theorem pow_card_dvd_det_of_ker {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Matrix (Fin n) (Fin n) F[X]) (w : F)
    (v : ι → (Fin n → F)) (hv : LinearIndependent F v)
    (hk : ∀ i, (B.map (Polynomial.eval w)).mulVec (v i) = 0) :
    (X - C w) ^ Fintype.card ι ∣ B.det := by
  have h := pow_finrank_dvd_det_of_le_ker B w (Submodule.span F (Set.range v)) (by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change _ ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hk i)
  rwa [finrank_span_eq_card hv] at h

/-- `k` independent kernel vectors of `B(w)` give `(X - w) ^ k ∣ det B`. -/
theorem pow_dvd_det_of_ker {n k : ℕ} (B : Matrix (Fin n) (Fin n) F[X]) (w : F)
    (v : Fin k → (Fin n → F)) (hv : LinearIndependent F v)
    (hk : ∀ i, (B.map (Polynomial.eval w)).mulVec (v i) = 0) : (X - C w) ^ k ∣ B.det := by
  simpa using pow_card_dvd_det_of_ker B w v hv hk

/-- An `n × n` polynomial matrix with nonzero determinant, nowhere vanishing, has at most
`natDegree (det B)` kernel points `(z t, u t)` whose vectors are independent in groups of `≤ n`. -/
theorem card_le_natDegree_det_of_fin {n m : ℕ} (B : Matrix (Fin n) (Fin n) F[X])
    (hB : B.det ≠ 0) (u : Fin m → (Fin n → F)) (z : Fin m → F)
    (hk : ∀ t, (B.map (Polynomial.eval (z t))).mulVec (u t) = 0)
    (hind : ∀ S : Finset (Fin m), S.card ≤ n → LinearIndependent F (fun t : S => u t))
    (hnz : ∀ w, B.map (Polynomial.eval w) ≠ 0) : m ≤ B.det.natDegree := by
  classical
  let Z := Finset.univ.image z
  let S : F → Finset (Fin m) := fun w => Finset.univ.filter (fun t => z t = w)
  have hcard : ∀ w, (S w).card < n := by
    intro w
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hlt
    have hli := hind T hT.le
    let K := LinearMap.ker (B.map (Polynomial.eval w)).mulVecLin
    have hle : Submodule.span F (Set.range (fun t : T => u t)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have hz : z t = w := (Finset.mem_filter.mp (hTS t.2)).2
      change _ ∈ LinearMap.ker _
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hz]
      exact hk t
    have hfr : n ≤ finrank F K := by
      have h := Submodule.finrank_mono hle
      rwa [finrank_span_eq_card hli, Fintype.card_coe, hT] at h
    have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K)
      (by rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
    have hzero : (B.map (Polynomial.eval w)).mulVecLin = 0 := LinearMap.ker_eq_top.mp htop
    apply hnz w
    ext i j
    have h := congrFun (LinearMap.congr_fun hzero (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply] using h
  have hdvd : ∀ w ∈ Z, (X - C w) ^ (S w).card ∣ B.det := by
    intro w _
    have h := pow_card_dvd_det_of_ker B w (fun t : S w => u t) (hind _ (hcard w).le)
      (fun t => by
        have hz : z t = w := (Finset.mem_filter.mp t.2).2
        have h := hk t
        rwa [hz] at h)
    rwa [Fintype.card_coe] at h
  have hprod : ∏ w ∈ Z, (X - C w) ^ (S w).card ∣ B.det := by
    apply Finset.prod_dvd_of_coprime _ hdvd
    intro a _ b _ hab
    exact IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id hab)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hB
  rw [Polynomial.natDegree_prod _ _ (fun w _ => pow_ne_zero _ (X_sub_C_ne_zero w))] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  have hm : ∑ w ∈ Z, (S w).card = m := by
    rw [← Finset.card_eq_sum_card_image z Finset.univ]
    simp
  omega

/-- The `4 × 4` case of `card_le_natDegree_det_of_fin`. -/
theorem card_le_natDegree_det {m : ℕ} (B : Matrix (Fin 4) (Fin 4) F[X]) (hB : B.det ≠ 0)
    (u : Fin m → (Fin 4 → F)) (z : Fin m → F)
    (hk : ∀ t, (B.map (Polynomial.eval (z t))).mulVec (u t) = 0)
    (hind : ∀ S : Finset (Fin m), S.card ≤ 4 → LinearIndependent F (fun t : S => u t))
    (hnz : ∀ w, B.map (Polynomial.eval w) ≠ 0) : m ≤ B.det.natDegree :=
  card_le_natDegree_det_of_fin B hB u z hk hind hnz

end OctonionRank
