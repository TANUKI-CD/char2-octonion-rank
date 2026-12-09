import OctonionRank.LowerBound.PolynomialMatrixOrder
import OctonionRank.LowerBound.ScaledSchurComplement

namespace OctonionRank

open Polynomial Matrix Module

variable {F : Type*} [Field F]

private theorem schur_order_of_determinant_identity
    (p L M r : F[X]) (hp : p ≠ 0) (hL : L ≠ 0) (hr : r ≠ 0) (n : ℕ)
    (hDet : p * r^n = L*M) (hOrder : (r^n).natTrailingDegree = L.natTrailingDegree) :
    M.natTrailingDegree = p.natTrailingDegree := by
  have hM : M ≠ 0 := by
    intro h
    rw [h,mul_zero] at hDet
    exact mul_ne_zero hp (pow_ne_zero _ hr) hDet
  have h := congrArg Polynomial.natTrailingDegree hDet
  rw [natTrailingDegree_mul hp (pow_ne_zero _ hr),natTrailingDegree_mul hL hM,hOrder] at h
  omega

set_option maxHeartbeats 700000 in
theorem cleared_radical_schur_orders
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (hN : Fintype.card n = 4)
    (L H E : Matrix m m F[X]) (P U : Matrix m n F[X]) (Q V : Matrix n m F[X])
    (J G : Matrix n n F[X]) (a : F) (ha : a ≠ 0) (d : F[X]) (hd : d.coeff 0 ≠ 0)
    (hLH : L*H = (X^2*C a) • 1) (hHL : H*L = (X^2*C a) • 1)
    (hForward : fromBlocks L P Q J * fromBlocks E U V ((X : F[X]) • G) =
      (X*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) F[X]))
    (hBackward : fromBlocks E U V ((X : F[X]) • G) * fromBlocks L P Q J =
      (X*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) F[X]))
    (hL0 : L.det ≠ 0) (hLOrder : L.det.natTrailingDegree = 8)
    (hComplete : (fromBlocks L P Q J).det ≠ 0) :
    let M := (X^2*C a) • J - Q*H*P
    let k := (fromBlocks L P Q J).det.natTrailingDegree
    let ell := finrank F ((M.map (eval 0)).mulVecLin.range)
    let u := finrank F ((G.map (eval 0)).mulVecLin.range)
    M.det.natTrailingDegree = k ∧ G.det.natTrailingDegree = 8-k ∧ u + 4 = ell + k := by
  dsimp only
  let r : F[X] := X^2*C a
  let M := r • J - Q*H*P
  let k := (fromBlocks L P Q J).det.natTrailingDegree
  have hr : r ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr ha)
  have hr4 : (r^4).natTrailingDegree = 8 := by
    have he : r^4 = X^8 * C (a^4) := by
      simp only [r,mul_pow,← pow_mul,← map_pow]
    rw [he,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr (pow_ne_zero _ ha)),
      natTrailingDegree_X_pow,natTrailingDegree_C,add_zero]
  have hLHr : L*H = r • (1 : Matrix m m F[X]) := hLH
  have hDet : (fromBlocks L P Q J).det * r ^ 4 = L.det * M.det := by
    calc
      _ = (fromBlocks L P Q J).det * r ^ Fintype.card n :=
        congrArg (fun j : ℕ => (fromBlocks L P Q J).det * r^j) hN.symm
      _ = _ := scaled_schur_determinant L H P Q J r hLHr
  have hMOrder : M.det.natTrailingDegree = k := by
    exact schur_order_of_determinant_identity _ _ _ _ hComplete hL0 hr 4 hDet (hr4.trans hLOrder.symm)
  have hScalar : (r*d) • (1 : Matrix n n F[X]) = Matrix.scalar n (X^2*(C a*d)) := by
    rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]
    exact congrArg (fun c : F[X] => Matrix.diagonal (fun _ : n => c)) (mul_assoc _ _ _)
  have hMG := scaled_schur_mul_inverse_corner L H E P U Q V J G r X d X_ne_zero hHL hForward
  have hGM := inverse_corner_mul_scaled_schur L H E P U Q V J G r X d X_ne_zero hLH hBackward
  change M*G = _ at hMG
  change G*M = _ at hGM
  rw [hScalar] at hMG hGM
  have hd' : (C a*d).coeff 0 ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero ha hd
  have hOrders := polynomial_det_orders_of_complementary_product M G _ hd' hMG hGM
  have hOrders' := polynomial_det_orders_of_complementary_product G M _ hd' hGM hMG
  let ell := finrank F ((M.map (eval 0)).mulVecLin.range)
  let u := finrank F ((G.map (eval 0)).mulVecLin.range)
  let y := finrank F ((M.map (eval 0)).mulVecLin.ker)
  let z := finrank F ((G.map (eval 0)).mulVecLin.ker)
  have hMdim := ((M.map (eval 0)).mulVecLin).finrank_range_add_finrank_ker
  have hGdim := ((G.map (eval 0)).mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,hN] at hMdim hGdim
  change ell + y = 4 at hMdim
  change u + z = 4 at hGdim
  change M.det.natTrailingDegree = y+u at hOrders
  change G.det.natTrailingDegree = z+ell at hOrders'
  change M.det.natTrailingDegree = k ∧ G.det.natTrailingDegree = 8-k ∧ u+4 = ell+k
  exact ⟨hMOrder,by omega,by omega⟩

end OctonionRank
