import OctonionRank.LowerBound.HomogeneousPolynomialDimensions
import Mathlib.Algebra.MvPolynomial.Division

namespace OctonionRank

open Module
open MvPolynomial
noncomputable section

variable {F σ : Type*} [Field F] [DecidableEq σ]

omit [DecidableEq σ] in
theorem homogeneous_of_X_mul {i : σ} {n : ℕ} {f : MvPolynomial σ F}
    (h : (X i * f).IsHomogeneous (n+1)) : f.IsHomogeneous n := by
  intro d hd
  have he : (X i * f).coeff (Finsupp.single i 1 + d) ≠ 0 := by
    rwa [coeff_X_mul]
  have hD : Finsupp.degree (Finsupp.single i 1 + d) = n+1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact h he
  rw [map_add,Finsupp.degree_single] at hD
  have hd' : Finsupp.degree d = n := by omega
  exact (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (R := ℕ) (σ := σ)) d).symm.trans hd'

def homogeneousMulX (i : σ) (n : ℕ) :
    homogeneousSubmodule σ F n →ₗ[F] homogeneousSubmodule σ F (n+1) where
  toFun p := ⟨X i * p.1,by
    have h := homogeneousSubmodule_mul (σ := σ) (R := F) 1 n
    simpa only [Nat.add_comm 1 n] using h (Submodule.mul_mem_mul (isHomogeneous_X F i) p.2)⟩
  map_add' p q := Subtype.ext (mul_add _ _ _)
  map_smul' s p := Subtype.ext (mul_smul_comm _ _ _)

def homogeneousExteriorBlock (n : ℕ) :
    (Fin 3 → homogeneousSubmodule (Fin 3) F (n+1)) →ₗ[F]
      (Fin 3 → homogeneousSubmodule (Fin 3) F (n+2)) :=
  LinearMap.pi ![
    (homogeneousMulX (0 : Fin 3) (n+1)).comp (LinearMap.proj 1) -
      (homogeneousMulX (1 : Fin 3) (n+1)).comp (LinearMap.proj 0),
    (homogeneousMulX (0 : Fin 3) (n+1)).comp (LinearMap.proj 2) -
      (homogeneousMulX (2 : Fin 3) (n+1)).comp (LinearMap.proj 0),
    (homogeneousMulX (1 : Fin 3) (n+1)).comp (LinearMap.proj 2) -
      (homogeneousMulX (2 : Fin 3) (n+1)).comp (LinearMap.proj 1)]

def homogeneousRadial (n : ℕ) :
    homogeneousSubmodule (Fin 3) F n →ₗ[F] (Fin 3 → homogeneousSubmodule (Fin 3) F (n+1)) :=
  LinearMap.pi (fun i => homogeneousMulX i n)

theorem homogeneous_exterior_kernel_eq_radial_range (n : ℕ) :
    (homogeneousExteriorBlock (F := F) n).ker = (homogeneousRadial (F := F) n).range := by
  ext p
  constructor
  · intro hp
    have hp0 : homogeneousExteriorBlock (F := F) n p = 0 := hp
    have h1 : X (0 : Fin 3) * (p 1).1 = X (1 : Fin 3) * (p 0).1 := by
      apply sub_eq_zero.mp
      exact congrArg Subtype.val (congrFun hp0 0)
    have h2 : X (0 : Fin 3) * (p 2).1 = X (2 : Fin 3) * (p 0).1 := by
      apply sub_eq_zero.mp
      exact congrArg Subtype.val (congrFun hp0 1)
    have hDiv : X (0 : Fin 3) ∣ (p 0).1 := by
      have hD : X (0 : Fin 3) ∣ X (1 : Fin 3) * (p 0).1 := ⟨(p 1).1,h1.symm⟩
      exact (X_dvd_mul_iff.mp hD).resolve_left (fun h => (show (0 : Fin 3) ≠ 1 by decide) (X_dvd_X.mp h))
    obtain ⟨q,hq⟩ := hDiv
    have hqH : q.IsHomogeneous n := homogeneous_of_X_mul (hq ▸ (p 0).2)
    refine ⟨⟨q,hqH⟩,?_⟩
    funext i
    apply Subtype.ext
    change X i * q = (p i).1
    fin_cases i
    · exact hq.symm
    · change X (1 : Fin 3) * q = (p 1).1
      apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
      rw [h1,hq]
      ring
    · change X (2 : Fin 3) * q = (p 2).1
      apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
      rw [h2,hq]
      ring
  · rintro ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [homogeneousExteriorBlock,homogeneousRadial,homogeneousMulX] <;> ring

theorem homogeneous_exterior_kernel_dimension (n : ℕ) :
    finrank F (homogeneousExteriorBlock (F := F) n).ker = (n+2).choose 2 := by
  rw [homogeneous_exterior_kernel_eq_radial_range]
  have hi : Function.Injective (homogeneousRadial (F := F) n) := by
    intro f g he
    have h := congrArg Subtype.val (congrFun he (0 : Fin 3))
    change X (0 : Fin 3) * f.1 = X (0 : Fin 3) * g.1 at h
    exact Subtype.ext (mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) h)
  rw [LinearMap.finrank_range_of_inj hi,ternary_homogeneous_polynomial_dimension]

end

end OctonionRank
