import OctonionRank.LowerBound.GradedGaleHilbert
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]

/-- The affine chart `x + u a + v b` around a point `x` of the projective plane. -/
noncomputable def chartAt (x a b : Fin 3 → F) :
    MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) F :=
  aeval (fun i => C (x i) + X 0 * C (a i) + X 1 * C (b i))

/-- Vanishing to order at least `s` at `x`, read in the chart `x + u a + v b`. -/
def VanishesToOrder (x a b : Fin 3 → F) (p : MvPolynomial (Fin 3) F) (s : ℕ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, m.degree < s → (chartAt x a b p).coeff m = 0

/-- Polynomials in two variables without monomials of degree below `s`. -/
def HighOrder (P : MvPolynomial (Fin 2) F) (s : ℕ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, m.degree < s → P.coeff m = 0

theorem highOrder_add {P Q : MvPolynomial (Fin 2) F} {s : ℕ} (hP : HighOrder P s)
    (hQ : HighOrder Q s) : HighOrder (P + Q) s := fun m hm => by
  have h1 := hP m hm
  have h2 := hQ m hm
  simp [h1,h2]

theorem highOrder_smul {P : MvPolynomial (Fin 2) F} {s : ℕ} (c : F) (hP : HighOrder P s) :
    HighOrder (c • P) s := fun m hm => by
  have h1 := hP m hm
  simp [h1]

theorem highOrder_zero (s : ℕ) : HighOrder (0 : MvPolynomial (Fin 2) F) s := fun m _ => by simp

theorem highOrder_mono {P : MvPolynomial (Fin 2) F} {s t : ℕ} (hP : HighOrder P s) (h : t ≤ s) :
    HighOrder P t := fun m hm => hP m (lt_of_lt_of_le hm h)

theorem highOrder_mul {P Q : MvPolynomial (Fin 2) F} {s t : ℕ} (hP : HighOrder P s)
    (hQ : HighOrder Q t) : HighOrder (P * Q) (s + t) := by
  intro m hm
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro pq hpq
  have he := Finset.mem_antidiagonal.mp hpq
  have hd : pq.1.degree + pq.2.degree = m.degree := by rw [← map_add,he]
  by_cases h1 : pq.1.degree < s
  · rw [hP _ h1,zero_mul]
  · rw [hQ _ (by omega),mul_zero]

theorem highOrder_mul_left {P Q : MvPolynomial (Fin 2) F} {s : ℕ} (hP : HighOrder P s) :
    HighOrder (P * Q) s := by
  simpa using highOrder_mul hP (show HighOrder Q 0 from fun m hm => absurd hm (Nat.not_lt_zero _))

theorem highOrder_sum {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Fin 2) F) {s : ℕ}
    (h : ∀ i ∈ S, HighOrder (P i) s) : HighOrder (∑ i ∈ S, P i) s := by
  intro m hm
  have : (∑ i ∈ S, P i).coeff m = ∑ i ∈ S, (P i).coeff m := by
    rw [AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply]
  rw [this]
  exact Finset.sum_eq_zero (fun i hi => h i hi m hm)

theorem highOrder_pow {P : MvPolynomial (Fin 2) F} (hP : HighOrder P 1) (n : ℕ) :
    HighOrder (P ^ n) n := by
  induction n with
  | zero => exact fun m hm => absurd hm (Nat.not_lt_zero _)
  | succ n ih => rw [pow_succ]; exact highOrder_mul ih hP

/-- A polynomial with nonzero constant term does not raise the order of a low-degree factor. -/
theorem eq_zero_of_unit_mul_highOrder {W P : MvPolynomial (Fin 2) F} {s : ℕ}
    (hW : W.coeff 0 ≠ 0) (hP : ∀ m ∈ P.support, m.degree < s) (hWP : HighOrder (W * P) s) :
    P = 0 := by
  by_contra hne
  have hne' : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty,Ne,MvPolynomial.support_eq_empty]; exact hne
  obtain ⟨m,hm,hmin⟩ := P.support.exists_min_image (fun m => m.degree) hne'
  have hc := hWP m (hP m hm)
  rw [MvPolynomial.coeff_mul,Finset.sum_eq_single (0,m)] at hc
  · exact (mul_ne_zero hW (MvPolynomial.mem_support_iff.mp hm)) hc
  · intro pq hpq hne2
    have he := Finset.mem_antidiagonal.mp hpq
    by_cases h2 : P.coeff pq.2 = 0
    · rw [h2,mul_zero]
    · have hdeg := hmin pq.2 (MvPolynomial.mem_support_iff.mpr h2)
      have hd : pq.1.degree + pq.2.degree = m.degree := by rw [← map_add,he]
      have h1 : pq.1.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h1
      exact absurd (Prod.ext h1 (by rw [← he,h1,zero_add])) hne2
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) h

/-- The linear form with coefficient vector `c`. -/
noncomputable def linForm (c : Fin 3 → F) : MvPolynomial (Fin 3) F := ∑ i, C (c i) * X i

theorem linForm_isHomogeneous (c : Fin 3 → F) : (linForm c).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X (c i) i

theorem chartAt_linForm (x a b c : Fin 3 → F) :
    chartAt x a b (linForm c) = C (dot c x) + X 0 * C (dot c a) + X 1 * C (dot c b) := by
  simp only [linForm,chartAt,map_sum,map_mul,aeval_C,aeval_X,dot,Fin.sum_univ_three,
    Algebra.algebraMap_eq_smul_one,smul_eq_C_mul,mul_one,map_add,C_mul]
  ring

theorem eval_linForm (c y : Fin 3 → F) : MvPolynomial.eval y (linForm c) = dot c y := by
  simp [linForm,dot,Fin.sum_univ_three]

/-- A frame `(x,a,b)` at a point with dual forms `m,u,v`. -/
structure PointFrame (x : Fin 3 → F) where
  a : Fin 3 → F
  b : Fin 3 → F
  m : Fin 3 → F
  u : Fin 3 → F
  v : Fin 3 → F
  mx : dot m x = 1
  ma : dot m a = 0
  mb : dot m b = 0
  ux : dot u x = 0
  ua : dot u a = 1
  ub : dot u b = 0
  vx : dot v x = 0
  va : dot v a = 0
  vb : dot v b = 1

theorem exists_pointFrame (x : Fin 3 → F) (hx : x ≠ 0) : Nonempty (PointFrame x) := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra hc; push_neg at hc; apply hx; funext i; fin_cases i <;> simp [hc.1,hc.2.1,hc.2.2]
  rcases hne with h | h | h
  · exact ⟨⟨![0,1,0],![0,0,1],![(x 0)⁻¹,0,0],![-(x 1 / x 0),1,0],![-(x 2 / x 0),0,1],
      by simp [dot,Fin.sum_univ_three,h],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]⟩⟩
  · exact ⟨⟨![1,0,0],![0,0,1],![0,(x 1)⁻¹,0],![1,-(x 0 / x 1),0],![0,-(x 2 / x 1),1],
      by simp [dot,Fin.sum_univ_three,h],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]⟩⟩
  · exact ⟨⟨![1,0,0],![0,1,0],![0,0,(x 2)⁻¹],![1,0,-(x 0 / x 2)],![0,1,-(x 1 / x 2)],
      by simp [dot,Fin.sum_univ_three,h],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three],
      by simp [dot,Fin.sum_univ_three]; field_simp; ring,
      by simp [dot,Fin.sum_univ_three],by simp [dot,Fin.sum_univ_three]⟩⟩

/-- In its frame, a point is the combination `m(y)x + u(y)a + v(y)b`. -/
theorem PointFrame.decompose {x : Fin 3 → F} (P : PointFrame x) (y : Fin 3 → F) :
    y = dot P.m y • x + dot P.u y • P.a + dot P.v y • P.b := by
  let R : Matrix (Fin 3) (Fin 3) F := Matrix.of ![P.m,P.u,P.v]
  let K : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => ![x,P.a,P.b] j i
  have hRK : R * K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R,K,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>
      first
      | simpa [dot,Fin.sum_univ_three] using P.mx | simpa [dot,Fin.sum_univ_three] using P.ma
      | simpa [dot,Fin.sum_univ_three] using P.mb | simpa [dot,Fin.sum_univ_three] using P.ux
      | simpa [dot,Fin.sum_univ_three] using P.ua | simpa [dot,Fin.sum_univ_three] using P.ub
      | simpa [dot,Fin.sum_univ_three] using P.vx | simpa [dot,Fin.sum_univ_three] using P.va
      | simpa [dot,Fin.sum_univ_three] using P.vb
  have hKR : K * R = 1 := mul_eq_one_comm.mp hRK
  have hy : y = (K * R).mulVec y := by rw [hKR,Matrix.one_mulVec]
  conv_lhs => rw [hy]
  funext i
  simp [R,K,Matrix.mulVec,Matrix.mul_apply,dotProduct,dot,Fin.sum_univ_three]
  ring

end OctonionRank
