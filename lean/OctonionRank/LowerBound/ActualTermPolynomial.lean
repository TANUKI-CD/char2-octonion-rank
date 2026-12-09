import OctonionRank.LowerBound.CompletedTermPolynomial
import OctonionRank.LowerBound.ZornTangentPolynomial
import OctonionRank.LowerBound.ReducibleGroupGale

namespace OctonionRank

open Polynomial Matrix
open scoped BigOperators

variable {F : Type*} [Field F]

def zornTermInputMatrix (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) : Matrix L (Fin 8) F := Matrix.of fun i j => d.b i.1 j

def zornTermOutputMatrix (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) : Matrix (Fin 8) L F := Matrix.of fun i j => d.c j.1 i

theorem zorn_term_input_matrix_mulVecLin
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) :
    (zornTermInputMatrix d L).mulVecLin = conicTermInput d L := by
  apply LinearMap.ext
  intro x
  funext i
  rfl

theorem zorn_term_output_matrix_mulVecLin
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) :
    (zornTermOutputMatrix d L).mulVecLin = conicTermOutput d L := by
  classical
  apply LinearMap.ext
  intro x
  rw [conicTermOutput_apply]
  funext i
  rw [Finset.sum_apply]
  change (∑ j : L, d.c j.1 i * x j) = ∑ j : L, x j * d.c j.1 i
  simp only [mul_comm]

theorem zorn_left_polynomial_affine_matrix (x w : Vec 8 F) :
    zornLeftCoordinateMatrix (zornPolynomialPencil x w) =
      (zornLeftCoordinateMatrix x).map C + (X : F[X]) • (zornLeftCoordinateMatrix w).map C := by
  rw [zorn_left_coordinate_matrix_map,zorn_left_coordinate_matrix_map]
  apply Matrix.ext
  intro i j
  let x' : Vec 8 F[X] := fun i => C (x i)
  let w' : Vec 8 F[X] := fun i => C (w i)
  have he : zornPolynomialPencil x w = x' + (X : F[X]) • w' := rfl
  rw [he]
  change zorn (x' + X • w') (Pi.single j 1) i =
    zorn x' (Pi.single j 1) i + X * zorn w' (Pi.single j 1) i
  rw [zorn_add_left,zorn_smul_left]
  rfl

theorem zorn_local_left_coordinate_matrix (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x : Vec 8 F) (h : ∀ i ∉ L, dot (d.a i) x = 0) :
    let O := zornTermOutputMatrix d L
    let I := zornTermInputMatrix d L
    zornLeftCoordinateMatrix x = O * diagonal (fun i : L => dot (d.a i.1) x) * I := by
  classical
  let O := zornTermOutputMatrix d L
  let I := zornTermInputMatrix d L
  change zornLeftCoordinateMatrix x = O * diagonal (fun i : L => dot (d.a i.1) x) * I
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  change zorn x (Pi.single j 1) i =
    ∑ k : L, d.c k.1 i * dot (d.a k.1) x * d.b k.1 j
  rw [Finset.sum_coe_sort L (fun k => d.c k i * dot (d.a k) x * d.b k j),zorn_evaluated_term_sum d]
  rw [Finset.sum_apply]
  change (∑ k, (dot (d.a k) x * dot (d.b k) (Pi.single j 1)) * d.c k i) = _
  have hDot (k : Fin 18) : dot (d.b k) (Pi.single j 1) = d.b k j := by
    simp [dot,Pi.single_apply,mul_ite]
  simp only [hDot]
  rw [← Finset.sum_subset (Finset.subset_univ L)
    (f := fun k => (dot (d.a k) x * d.b k j) * d.c k i) (by
      intro k _ hk
      rw [h k hk,zero_mul,zero_mul])]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem zorn_local_polynomial_factorization (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x w : Vec 8 F)
    (hx : ∀ i ∉ L, dot (d.a i) x = 0) (hw : ∀ i ∉ L, dot (d.a i) w = 0) :
    let O := zornTermOutputMatrix d L
    let I := zornTermInputMatrix d L
    let a : L → F := fun i => dot (d.a i.1) x
    let b : L → F := fun i => dot (d.a i.1) w
    zornLeftCoordinateMatrix (zornPolynomialPencil x w) =
      O.map C * diagonal (polynomialLinearWeights a b) * I.map C := by
  classical
  let O := zornTermOutputMatrix d L
  let I := zornTermInputMatrix d L
  let a : L → F := fun i => dot (d.a i.1) x
  let b : L → F := fun i => dot (d.a i.1) w
  change zornLeftCoordinateMatrix (zornPolynomialPencil x w) =
    O.map C * diagonal (polynomialLinearWeights a b) * I.map C
  have hX : zornLeftCoordinateMatrix x = O * diagonal a * I := zorn_local_left_coordinate_matrix d L x hx
  have hW : zornLeftCoordinateMatrix w = O * diagonal b * I := zorn_local_left_coordinate_matrix d L w hw
  rw [zorn_left_polynomial_affine_matrix,hX,hW]
  apply Matrix.ext
  intro i j
  have expand (c : L → F) : ((O * diagonal c * I).map C) i j =
      ∑ k : L, C (O i k) * C (c k) * C (I k j) := by
    change C ((O * diagonal c * I) i j) = _
    rw [Matrix.mul_apply,map_sum]
    simp only [Matrix.mul_diagonal,map_mul]
  rw [Matrix.add_apply,Matrix.smul_apply,expand a,expand b,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  change (∑ k, C (O i k)*C (a k)*C (I k j)) + X * (∑ k, C (O i k)*C (b k)*C (I k j)) =
    ∑ k, C (O i k) * (C (a k)+X*C (b k)) * C (I k j)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end OctonionRank
