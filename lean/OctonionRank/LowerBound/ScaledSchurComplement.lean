import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Abel

namespace OctonionRank

open Matrix

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem scaled_schur_determinant
    (L H : Matrix m m R) (P : Matrix m n R) (Q : Matrix n m R) (J : Matrix n n R)
    (r : R) (hL : L*H = r • 1) :
    (Matrix.fromBlocks L P Q J).det * r ^ Fintype.card n =
      L.det * (r • J - Q*H*P).det := by
  let T := Matrix.fromBlocks (1 : Matrix m m R) (-(H*P)) 0 (r • (1 : Matrix n n R))
  have hT : (Matrix.fromBlocks L P Q J) * T = Matrix.fromBlocks L 0 Q (r • J - Q*H*P) := by
    change _ * Matrix.fromBlocks (1 : Matrix m m R) (-(H*P)) 0 (r • (1 : Matrix n n R)) = _
    rw [Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_neg,
      ← Matrix.mul_assoc L H P,hL,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
      neg_add_cancel,Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_neg,Matrix.mul_smul,
      Matrix.mul_one,← Matrix.mul_assoc,add_comm,← sub_eq_add_neg]
  have hDet := congrArg Matrix.det hT
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂] at hDet
  have hTdet : T.det = r ^ Fintype.card n := by
    change (Matrix.fromBlocks (1 : Matrix m m R) (-(H*P)) 0 (r • (1 : Matrix n n R))).det = _
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_smul,Matrix.det_one,mul_one]
  rwa [hTdet] at hDet

theorem scaled_schur_mul_inverse_corner [IsDomain R]
    (L H E : Matrix m m R) (P U : Matrix m n R) (Q V : Matrix n m R) (J G : Matrix n n R)
    (r a d : R) (ha : a ≠ 0) (hH : H*L = r • 1)
    (h : Matrix.fromBlocks L P Q J * Matrix.fromBlocks E U V (a • G) =
      (a*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) R)) :
    (r • J - Q*H*P)*G = (r*d) • 1 := by
  rw [Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,Matrix.fromBlocks_smul,smul_zero,smul_zero,
    Matrix.fromBlocks_inj] at h
  have h12 : L*U + P*(a • G) = 0 := h.2.1
  have h22 : Q*U + J*(a • G) = (a*d) • 1 := h.2.2.2
  have he := congrArg (fun X : Matrix m n R => H*X) h12
  change H*(L*U + P*(a • G)) = H*0 at he
  rw [Matrix.mul_add,← Matrix.mul_assoc H L U,hH,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_zero] at he
  have hU : r • U = -(H*(P*(a • G))) := eq_neg_of_add_eq_zero_left he
  have hL : a • ((r • J - Q*H*P)*G) = a • ((r*d) • (1 : Matrix n n R)) := by
    calc
      a • ((r • J - Q*H*P)*G)
          = r • (J*(a • G)) - Q*(H*(P*(a • G))) := by
            rw [← Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc]
      _ = r • (Q*U + J*(a • G)) := by
            rw [smul_add,← Matrix.mul_smul Q r U,hU,Matrix.mul_neg]
            abel
      _ = a • ((r*d) • (1 : Matrix n n R)) := by
            rw [h22,smul_smul,smul_smul]
            congr 1
            rw [mul_left_comm]
  exact (smul_right_injective (Matrix n n R) ha) hL

theorem inverse_corner_mul_scaled_schur [IsDomain R]
    (L H E : Matrix m m R) (P U : Matrix m n R) (Q V : Matrix n m R) (J G : Matrix n n R)
    (r a d : R) (ha : a ≠ 0) (hH : L*H = r • 1)
    (h : Matrix.fromBlocks E U V (a • G) * Matrix.fromBlocks L P Q J =
      (a*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) R)) :
    G*(r • J - Q*H*P) = (r*d) • 1 := by
  have hHt := congrArg Matrix.transpose hH
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at hHt
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul,Matrix.fromBlocks_transpose,Matrix.transpose_smul,Matrix.transpose_one] at ht
  have he := scaled_schur_mul_inverse_corner Lᵀ Hᵀ Eᵀ Qᵀ Vᵀ Pᵀ Uᵀ Jᵀ Gᵀ r a d ha hHt ht
  have he' := congrArg Matrix.transpose he
  simpa only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_transpose,Matrix.transpose_one,Matrix.mul_assoc] using he'

end OctonionRank
