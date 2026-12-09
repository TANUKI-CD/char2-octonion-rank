import OctonionRank.Algebra
import OctonionRank.LowerBound.PolynomialMatrixOrder

namespace OctonionRank

open Polynomial Module

variable {R : Type*} [CommRing R]

def zornLeftCoordinateMatrix (x : Vec 8 R) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => zorn x (Pi.single j 1) i

theorem zorn_left_coordinate_matrix_map {S : Type*} [CommRing S]
    (f : R →+* S) (x : Vec 8 R) :
    (zornLeftCoordinateMatrix x).map f = zornLeftCoordinateMatrix (fun i => f (x i)) := by
  ext i j
  have h := congrFun (map_zorn f x (Pi.single j 1)) i
  have hs : (fun u => f ((Pi.single j 1 : Vec 8 R) u)) = (Pi.single j 1 : Vec 8 S) := by
    funext u
    by_cases hu : u = j <;> simp [hu]
  rw [hs] at h
  exact h

theorem zorn_left_coordinate_matrix_mulVecLin (x : Vec 8 R) :
    (zornLeftCoordinateMatrix x).mulVecLin = zornLeft x := by
  apply (Pi.basisFun R (Fin 8)).ext
  intro i
  rw [Pi.basisFun_apply]
  change (zornLeftCoordinateMatrix x).mulVec (Pi.single i 1) = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem zorn_left_coordinate_matrix_conjugate_product (x : Vec 8 R) :
    zornLeftCoordinateMatrix x * zornLeftCoordinateMatrix (zornConjugate x) =
        Matrix.scalar (Fin 8) (zornNorm x) ∧
    zornLeftCoordinateMatrix (zornConjugate x) * zornLeftCoordinateMatrix x =
        Matrix.scalar (Fin 8) (zornNorm x) := by
  have he : Matrix.scalar (Fin 8) (zornNorm x) = zornNorm x • (1 : Matrix (Fin 8) (Fin 8) R) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.scalar_apply,h]
  have hinj : Function.Injective
      (fun A : Matrix (Fin 8) (Fin 8) R => A.mulVecLin) := by
    intro A B h
    ext i j
    have he := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    change A.mulVec (Pi.single j 1) i = B.mulVec (Pi.single j 1) i at he
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
    exact he
  constructor
  · apply hinj
    change (zornLeftCoordinateMatrix x * zornLeftCoordinateMatrix (zornConjugate x)).mulVecLin =
      (Matrix.scalar (Fin 8) (zornNorm x)).mulVecLin
    rw [Matrix.mulVecLin_mul,zorn_left_coordinate_matrix_mulVecLin,zorn_left_coordinate_matrix_mulVecLin,he]
    apply LinearMap.ext
    intro v
    change zorn x (zorn (zornConjugate x) v) =
      (zornNorm x • (1 : Matrix (Fin 8) (Fin 8) R)).mulVec v
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,zorn_left_conjugate]
  · apply hinj
    change (zornLeftCoordinateMatrix (zornConjugate x) * zornLeftCoordinateMatrix x).mulVecLin =
      (Matrix.scalar (Fin 8) (zornNorm x)).mulVecLin
    rw [Matrix.mulVecLin_mul,zorn_left_coordinate_matrix_mulVecLin,zorn_left_coordinate_matrix_mulVecLin,he]
    apply LinearMap.ext
    intro v
    change zorn (zornConjugate x) (zorn x v) =
      (zornNorm x • (1 : Matrix (Fin 8) (Fin 8) R)).mulVec v
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,zorn_conjugate_left]

variable {F : Type*} [Field F]

noncomputable def zornPolynomialPencil (x w : Vec 8 F) : Vec 8 F[X] :=
  fun i => C (x i) + X * C (w i)

theorem zorn_polynomial_pencil_norm (x w : Vec 8 F) :
    zornNorm (zornPolynomialPencil x w) = C (zornNorm x) + X * C (zornPolar x w) + X^2 * C (zornNorm w) := by
  simp only [zornNorm,zornPolar,zornPolynomialPencil,
    map_add,map_sub,map_mul]
  ring

theorem zorn_polynomial_pencil_conjugate (x w : Vec 8 F) :
    zornConjugate (zornPolynomialPencil x w) = zornPolynomialPencil (zornConjugate x) (zornConjugate w) := by
  funext i
  fin_cases i <;> simp [zornConjugate,zornPolynomialPencil] <;> ring

theorem zorn_polynomial_pencil_evaluate_zero (x w : Vec 8 F) :
    (zornLeftCoordinateMatrix (zornPolynomialPencil x w)).map (Polynomial.eval 0) =
      zornLeftCoordinateMatrix x := by
  change (zornLeftCoordinateMatrix (zornPolynomialPencil x w)).map (Polynomial.evalRingHom 0) = _
  rw [zorn_left_coordinate_matrix_map]
  congr 1
  funext i
  simp [zornPolynomialPencil,Polynomial.coe_evalRingHom]

theorem zorn_null_radical_polynomial_inverse (x w : Vec 8 F)
    (hx : zornNorm x = 0) (hp : zornPolar x w = 0) :
    let L := zornLeftCoordinateMatrix (zornPolynomialPencil x w)
    let H := zornLeftCoordinateMatrix (zornPolynomialPencil (zornConjugate x) (zornConjugate w))
    L * H = Matrix.scalar (Fin 8) (X^2 * C (zornNorm w)) ∧
    H * L = Matrix.scalar (Fin 8) (X^2 * C (zornNorm w)) := by
  dsimp only
  rw [← zorn_polynomial_pencil_conjugate]
  have h := zorn_left_coordinate_matrix_conjugate_product (zornPolynomialPencil x w)
  rw [zorn_polynomial_pencil_norm,hx,hp,map_zero,mul_zero,add_zero,zero_add] at h
  exact h

theorem zorn_null_radical_polynomial_determinant_order (x w : Vec 8 F)
    (hx0 : x ≠ 0) (hx : zornNorm x = 0) (hp : zornPolar x w = 0) (hw : zornNorm w ≠ 0) :
    (zornLeftCoordinateMatrix (zornPolynomialPencil x w)).det.natTrailingDegree = 8 := by
  obtain ⟨hL,hH⟩ := zorn_null_radical_polynomial_inverse x w hx hp
  have h := polynomial_det_orders_of_complementary_product _ _ (C (zornNorm w))
    (by simpa using hw) hL hH
  rw [zorn_polynomial_pencil_evaluate_zero,zorn_polynomial_pencil_evaluate_zero,
    zorn_left_coordinate_matrix_mulVecLin,zorn_left_coordinate_matrix_mulVecLin] at h
  have hRank := zornLeft_four_at_null hx0 hx
  have hDim := (zornLeft x).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hRank] at hDim
  have hx' : zornConjugate x ≠ 0 := by
    intro he
    have h' := congrArg zornConjugate he
    have hz : zornConjugate (0 : Vec 8 F) = 0 := by funext i; fin_cases i <;> simp [zornConjugate]
    rw [zornConjugate_involutive,hz] at h'
    exact hx0 h'
  have hBarRank := zornLeft_four_at_null hx' ((zornNorm_conjugate x).trans hx)
  have hKer : finrank F (zornLeft x).ker = 4 := by omega
  rw [hKer,hBarRank] at h
  exact h

end OctonionRank
