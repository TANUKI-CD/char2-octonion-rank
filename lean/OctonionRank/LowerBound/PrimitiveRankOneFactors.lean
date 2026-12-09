import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace OctonionRank

variable {R I J : Type*} [CommRing R] [IsDomain R]
variable [Fintype I] [Fintype J]

theorem rank_one_matrix_primitive_factors [NormalizedGCDMonoid R]
    (M : Matrix I J R) (hNonzero : ∃ i j, M i j ≠ 0)
    (hMinors : ∀ i i' j j', M i j * M i' j' = M i j' * M i' j) :
    ∃ (d : R) (f : I → R) (g : J → R), d ≠ 0 ∧
      Finset.univ.gcd f = 1 ∧ Finset.univ.gcd g = 1 ∧
      ∀ i j, M i j = d*f i*g j := by
  classical
  obtain ⟨i₀,j₀,hPivot⟩ := hNonzero
  let col (i : I) := M i j₀
  let a := Finset.univ.gcd col
  have ha : a ≠ 0 := fun hz =>
    hPivot (Finset.gcd_eq_zero_iff.mp hz i₀ (Finset.mem_univ _))
  obtain ⟨f,hf,hGcd⟩ := Finset.extract_gcd col (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
  have hCol (i : I) : M i j₀ = a*f i := hf i (Finset.mem_univ i)
  have hF0 : f i₀ ≠ 0 := fun h => hPivot (by rw [hCol,h,mul_zero])
  have hRel (i : I) (j : J) : M i j * f i₀ = M i₀ j * f i := by
    apply mul_left_cancel₀ ha
    calc
      a*(M i j*f i₀) = M i j*M i₀ j₀ := by rw [hCol]; ring
      _ = M i j₀*M i₀ j := hMinors i i₀ j j₀
      _ = a*(M i₀ j*f i) := by rw [hCol]; ring
  have hDiv (j : J) : f i₀ ∣ M i₀ j := by
    have hAll : f i₀ ∣ Finset.univ.gcd (fun i => M i₀ j*f i) := by
      apply Finset.dvd_gcd
      intro i _
      rw [← hRel]
      exact dvd_mul_left _ _
    have hAssoc := Finset.gcd_mul_left' (Finset.univ : Finset I) f (M i₀ j)
    rw [hGcd,mul_one] at hAssoc
    exact hAll.trans hAssoc.dvd
  choose w hw using hDiv
  have hFactor (i : I) (j : J) : M i j = f i*w j := by
    apply mul_right_cancel₀ hF0
    rw [hRel,hw]
    ring
  let d := Finset.univ.gcd w
  have hd : d ≠ 0 := fun hz =>
    hPivot (by rw [hFactor, Finset.gcd_eq_zero_iff.mp hz j₀ (Finset.mem_univ _), mul_zero])
  obtain ⟨g,hg,hG⟩ := Finset.extract_gcd w (Finset.univ_nonempty_iff.mpr ⟨j₀⟩)
  refine ⟨d,f,g,hd,hGcd,hG,fun i j => ?_⟩
  rw [hFactor,hg j (Finset.mem_univ _)]
  ring

theorem multivariate_rank_one_matrix_primitive_factors {K σ : Type*} [Field K]
    (M : Matrix I J (MvPolynomial σ K)) (hNonzero : ∃ i j, M i j ≠ 0)
    (hMinors : ∀ i i' j j', M i j * M i' j' = M i j' * M i' j) :
    ∃ (d : MvPolynomial σ K) (f : I → MvPolynomial σ K) (g : J → MvPolynomial σ K),
      d ≠ 0 ∧ (∀ p, (∀ i, p ∣ f i) → IsUnit p) ∧
      (∀ p, (∀ j, p ∣ g j) → IsUnit p) ∧ ∀ i j, M i j = d*f i*g j := by
  letI : StrongNormalizationMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial σ K)
  obtain ⟨d,f,g,hd,hf,hg,hM⟩ := rank_one_matrix_primitive_factors M hNonzero hMinors
  refine ⟨d,f,g,hd,?_,?_,hM⟩
  · intro p hp
    apply isUnit_of_dvd_one
    rw [← hf]
    exact Finset.dvd_gcd (fun i _ => hp i)
  · intro p hp
    apply isUnit_of_dvd_one
    rw [← hg]
    exact Finset.dvd_gcd (fun j _ => hp j)

end OctonionRank
