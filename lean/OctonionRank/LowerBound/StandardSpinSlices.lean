import OctonionRank.LowerBound.SpinXi
import OctonionRank.LowerBound.SmoothConicFrame

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def standardSpinCoordinates : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F where
  toFun w := ![w.1 0,w.1 1,w.1 2,w.1 3,w.2 0,w.2 3,w.2 2,w.2 1]
  invFun w := (![w 0,w 1,w 2,w 3],![w 4,w 7,w 6,w 5])
  left_inv w := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv w := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

def standardSpinCopyOperator (x : Vec 8 F) : Vec 4 F →ₗ[F] Vec 4 F where
  toFun u := ![x 4 * u 0 + x 2 * u 3 + x 3 * u 2,
    x 4 * u 1 + x 5 * u 2 + x 6 * u 3,
    x 6 * u 0 + x 1 * u 2 + x 2 * u 1,
    x 5 * u 0 + x 3 * u 1 + x 1 * u 3]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by funext i; fin_cases i <;> simp <;> ring

def standardSpinSlice (x : Vec 8 F) :
    (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F) :=
  standardSpinCoordinates.symm.toLinearMap.comp ((zornLeft x).comp standardSpinCoordinates.toLinearMap)

variable [CharP F 2]

theorem standard_spin_slice_blocks (x : Vec 8 F) (u v : Vec 4 F) :
    standardSpinSlice x (u,v) =
      (x 0 • u + standardSpinCopyOperator x v + (x 1 + x 4) • v,
        standardSpinCopyOperator x u + x 7 • v) := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [standardSpinSlice,standardSpinCoordinates,zornLeft,zorn,standardSpinCopyOperator,Matrix.vecHead,Matrix.vecTail] <;>
    first | linear_combination -(x 4 * v 0) * hTwo |
      linear_combination -(x 5 * v 2 + x 4 * v 1) * hTwo |
      linear_combination -(x 6 * v 0 + x 1 * v 2) * hTwo |
      linear_combination -(x 4 * v 3 + x 1 * v 3) * hTwo |
      linear_combination -(x 3 * u 2) * hTwo |
      linear_combination -(x 2 * u 1) * hTwo |
      linear_combination -(x 1 * u 3) * hTwo

theorem standard_spin_xi_scalar (x : Vec 8 F) :
    spinXi (standardSpinSlice x) = (x 1 + x 4) • LinearMap.id := by
  apply LinearMap.ext
  intro u
  change (standardSpinSlice x (0,u)).1 + (standardSpinSlice x (u,0)).2 = _
  rw [standard_spin_slice_blocks,standard_spin_slice_blocks]
  simp only [smul_zero,zero_add,add_zero]
  rw [add_comm (standardSpinCopyOperator x u),add_assoc,← two_smul F]
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [hTwo,zero_smul,add_zero]
  rfl

omit [CharP F 2] in
def standardSpinCopyPairing : Vec 4 F →ₗ[F] Vec 4 F where
  toFun v := ![v 1,v 0,v 3,v 2]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

theorem standard_spin_copy_operator_alternating (x : Vec 8 F) (u : Vec 4 F) :
    dot u (standardSpinCopyPairing (standardSpinCopyOperator x u)) = 0 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp [dot,Fin.sum_univ_succ,standardSpinCopyPairing,standardSpinCopyOperator]
  linear_combination (x 4 * u 0 * u 1 + x 5 * u 0 * u 2 + x 6 * u 0 * u 3 +
    x 3 * u 1 * u 2 + x 2 * u 1 * u 3 + x 1 * u 2 * u 3) * hTwo

omit [CharP F 2] in
theorem standard_spin_copy_operator_contraction (x : Vec 8 F) :
    standardSpinCopyPairing (standardSpinCopyOperator x (Pi.single 1 1)) 0 +
      standardSpinCopyPairing (standardSpinCopyOperator x (Pi.single 3 1)) 2 = x 1 + x 4 := by
  simp [standardSpinCopyPairing,standardSpinCopyOperator,add_comm]

theorem zorn_smooth_frame_from_standard_autotopy [IsAlgClosed F]
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) :
    ∃ g : ZornAutotopy F,
      g.first (Pi.single 0 1) = p ∧ g.first (Pi.single 7 1) = q ∧
      g.first ((zornStandardQuadFrame (F := F)).u₂ + zornStandardQuadFrame.v₂) = z ∧
      ∀ x, zornNorm (g.first x) = zornNorm x := by
  let U := pairOrthogonal (⊤ : Submodule F (Vec 8 F)) p q
  have hReg : ZornPolarRegular U := by
    apply pairOrthogonal_regular _ Submodule.mem_top Submodule.mem_top hp hq hpq
    intro x _ hx
    obtain ⟨y,hy⟩ := exists_polar_eq_one hx
    exact ⟨y,Submodule.mem_top,hy⟩
  have hzU : z ∈ U := ⟨Submodule.mem_top,hpz,hqz⟩
  have hz0 : z ≠ 0 := by
    intro h
    simp [h,zornNorm] at hz
  obtain ⟨w,hw,hzw⟩ := hReg z hzU hz0
  have hwz : zornPolar w z = 1 := (zornPolar_symm w z).trans hzw
  let P := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (zornNorm w)
  have hP : P.degree ≠ 0 := by
    intro h
    have h' : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    simp [P,Polynomial.coeff_X_pow,Polynomial.coeff_X] at h'
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P hP
  let u₂ := w + a • z
  have hu₂ : u₂ ∈ U := U.add_mem hw (U.smul_mem _ hzU)
  have hNu₂ : zornNorm u₂ = 0 := by
    have he : a^2 + a + zornNorm w = 0 := by simpa [Polynomial.IsRoot,P] using ha
    change zornNorm (w + a • z) = 0
    rw [zornNorm_add,zornNorm_smul,hz,zornPolar_smul_right,hwz]
    linear_combination he
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hu₂z : zornPolar u₂ z = 1 := by
    change zornPolar (w + a • z) z = 1
    rw [zornPolar_add_left,zornPolar_smul_left,hwz,zornPolar_self,hTwo,zero_mul,mul_zero,add_zero]
  let v₂ := z - u₂
  have hv₂ : v₂ ∈ U := U.sub_mem hzU hu₂
  have hNuV₂ : zornNorm v₂ = 0 := by
    change zornNorm (z - u₂) = 0
    rw [sub_eq_add_neg,← neg_one_smul F u₂,zornNorm_add,zornNorm_smul,hNu₂,mul_zero,
      zornPolar_smul_right,zornPolar_symm z u₂,hu₂z,hz]
    ring
  have hP₂ : zornPolar u₂ v₂ = 1 := by
    change zornPolar u₂ (z - u₂) = 1
    rw [sub_eq_add_neg,← neg_one_smul F u₂,zornPolar_add_right,zornPolar_smul_right,
      zornPolar_self,hNu₂,mul_zero,mul_zero,add_zero,hu₂z]
  let T : ZornQuadFrame F :=
    ⟨p,q,u₂,v₂,hp,hq,hNu₂,hNuV₂,hpq,hP₂,hu₂.2,hv₂.2⟩
  obtain ⟨g,hgp,hgq,hgu,hgv,hNorm⟩ := zorn_isometric_first_autotopy_maps_quad_frame zornStandardQuadFrame T
  refine ⟨g,hgp,hgq,?_,hNorm⟩
  rw [map_add,hgu,hgv]
  change u₂ + (z-u₂) = z
  abel

theorem standard_spin_copy_operator_square (x : Vec 8 F) (u : Vec 4 F) :
    standardSpinCopyOperator x (standardSpinCopyOperator x u) =
      (x 1 + x 4) • standardSpinCopyOperator x u +
        (x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • u := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  funext i
  fin_cases i <;> simp [standardSpinCopyOperator] <;>
    first | linear_combination (x 2 * x 3 * u 1 - x 1 * x 4 * u 0) * hTwo |
      linear_combination (x 5 * x 6 * u 0 - x 1 * x 4 * u 1) * hTwo |
      linear_combination (x 2 * x 6 * u 3 - x 1 * x 4 * u 2) * hTwo |
      linear_combination (x 3 * x 5 * u 2 - x 1 * x 4 * u 3) * hTwo

theorem standard_spin_copy_operator_is_primitive_of_square_zero
    (x : Vec 8 F) (h : ∀ u, standardSpinCopyOperator x (standardSpinCopyOperator x u) = 0)
    (hNonScalar : ∀ s : F, standardSpinCopyOperator x ≠ s • LinearMap.id) :
    x 1 + x 4 = 0 := by
  by_contra hn
  let w := x 1 * x 4 + x 2 * x 5 + x 3 * x 6
  apply hNonScalar (-w / (x 1 + x 4))
  apply LinearMap.ext
  intro u
  have he := standard_spin_copy_operator_square x u
  rw [h u] at he
  have h' : (x 1 + x 4) • standardSpinCopyOperator x u = (-w) • u := by
    have h0 : (x 1 + x 4) • standardSpinCopyOperator x u + w • u = 0 := he.symm
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  change standardSpinCopyOperator x u = (-w / (x 1 + x 4)) • u
  have hs := congrArg (fun v : Vec 4 F => (x 1 + x 4)⁻¹ • v) h'
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul,smul_smul,mul_comm,← div_eq_mul_inv] at hs
  exact hs

omit [CharP F 2] in
theorem standard_spin_copy_pairing_injective :
    Function.Injective (standardSpinCopyPairing (F := F)) := by
  have h : Function.LeftInverse standardSpinCopyPairing (standardSpinCopyPairing (F := F)) := by
    intro u
    funext i
    fin_cases i <;> rfl
  exact h.injective

theorem standard_spin_copy_operator_of_alternating
    (A : Vec 4 F →ₗ[F] Vec 4 F)
    (hAlt : ∀ u, dot u (standardSpinCopyPairing (A u)) = 0) :
    ∃ x : Vec 8 F, A = standardSpinCopyOperator x := by
  classical
  let T := standardSpinCopyPairing.comp A
  let b (i : Fin 4) : Vec 4 F := Pi.single i 1
  have hDot (i : Fin 4) (w : Vec 4 F) : dot (b i) w = w i := by
    simp [b,dot,Pi.single_apply,ite_mul]
  have hExpand (u v w : Vec 4 F) : dot (u+v) w = dot u w + dot v w := by
    simp [dot,add_mul,Finset.sum_add_distrib]
  have hDiag (i : Fin 4) : T (b i) i = 0 := by
    have h := hAlt (b i)
    change dot (b i) (T (b i)) = 0 at h
    rwa [hDot] at h
  have hSym (i j : Fin 4) : T (b i) j = T (b j) i := by
    have h := hAlt (b i + b j)
    change dot (b i + b j) (T (b i+b j)) = 0 at h
    rw [hExpand,map_add,hDot,hDot,Pi.add_apply,Pi.add_apply,hDiag i,hDiag j,zero_add,add_zero] at h
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hne (x : F) : -x = x := by
      exact (eq_neg_of_add_eq_zero_left (by rw [← two_mul,hTwo,zero_mul])).symm
    rw [add_eq_zero_iff_eq_neg,hne,eq_comm] at h
    exact h
  let x : Vec 8 F := ![0,T (b 3) 2,T (b 3) 1,T (b 2) 1,T (b 1) 0,T (b 2) 0,T (b 3) 0,0]
  have he : T = standardSpinCopyPairing.comp (standardSpinCopyOperator x) := by
    apply (Pi.basisFun F (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    change T (b j) = _
    funext i
    fin_cases i <;> fin_cases j <;>
      simp [standardSpinCopyPairing,standardSpinCopyOperator,x,b,hDiag,hSym] <;>
      exact hSym 1 0
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro u
  exact standard_spin_copy_pairing_injective (LinearMap.congr_fun he u)

end OctonionRank
