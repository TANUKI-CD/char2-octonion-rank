import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! A normalization procedure for polynomial identities in characteristic two: after `ring_nf`,
integer coefficients are reduced modulo two by rewriting. -/

namespace OctonionRank.CharTwoNorm

variable {F : Type*} [CommRing F] [CharP F 2]

private theorem two_z : (2 : F) = 0 := CharTwo.two_eq_zero

theorem m2 (x : F) : x * 2 = 0 := by rw [two_z, mul_zero]
theorem m3 (x : F) : x * 3 = x := by rw [show (3 : F) = 1 + 2 by norm_num, two_z]; ring
theorem m4 (x : F) : x * 4 = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, two_z]; ring
theorem m5 (x : F) : x * 5 = x := by rw [show (5 : F) = 1 + 2 * 2 by norm_num, two_z]; ring
theorem m6 (x : F) : x * 6 = 0 := by rw [show (6 : F) = 2 * 3 by norm_num, two_z]; ring
theorem m7 (x : F) : x * 7 = x := by rw [show (7 : F) = 1 + 2 * 3 by norm_num, two_z]; ring
theorem m8 (x : F) : x * 8 = 0 := by rw [show (8 : F) = 2 * 4 by norm_num, two_z]; ring
theorem m9 (x : F) : x * 9 = x := by rw [show (9 : F) = 1 + 2 * 4 by norm_num, two_z]; ring
theorem m10 (x : F) : x * 10 = 0 := by rw [show (10 : F) = 2 * 5 by norm_num, two_z]; ring
theorem m11 (x : F) : x * 11 = x := by rw [show (11 : F) = 1 + 2 * 5 by norm_num, two_z]; ring
theorem m12 (x : F) : x * 12 = 0 := by rw [show (12 : F) = 2 * 6 by norm_num, two_z]; ring
theorem m13 (x : F) : x * 13 = x := by rw [show (13 : F) = 1 + 2 * 6 by norm_num, two_z]; ring
theorem m14 (x : F) : x * 14 = 0 := by rw [show (14 : F) = 2 * 7 by norm_num, two_z]; ring
theorem m15 (x : F) : x * 15 = x := by rw [show (15 : F) = 1 + 2 * 7 by norm_num, two_z]; ring
theorem m16 (x : F) : x * 16 = 0 := by rw [show (16 : F) = 2 * 8 by norm_num, two_z]; ring
theorem m17 (x : F) : x * 17 = x := by rw [show (17 : F) = 1 + 2 * 8 by norm_num, two_z]; ring
theorem m18 (x : F) : x * 18 = 0 := by rw [show (18 : F) = 2 * 9 by norm_num, two_z]; ring
theorem m19 (x : F) : x * 19 = x := by rw [show (19 : F) = 1 + 2 * 9 by norm_num, two_z]; ring
theorem m20 (x : F) : x * 20 = 0 := by rw [show (20 : F) = 2 * 10 by norm_num, two_z]; ring
theorem m21 (x : F) : x * 21 = x := by rw [show (21 : F) = 1 + 2 * 10 by norm_num, two_z]; ring
theorem m22 (x : F) : x * 22 = 0 := by rw [show (22 : F) = 2 * 11 by norm_num, two_z]; ring
theorem m23 (x : F) : x * 23 = x := by rw [show (23 : F) = 1 + 2 * 11 by norm_num, two_z]; ring
theorem m24 (x : F) : x * 24 = 0 := by rw [show (24 : F) = 2 * 12 by norm_num, two_z]; ring
theorem m25 (x : F) : x * 25 = x := by rw [show (25 : F) = 1 + 2 * 12 by norm_num, two_z]; ring
theorem m26 (x : F) : x * 26 = 0 := by rw [show (26 : F) = 2 * 13 by norm_num, two_z]; ring
theorem m27 (x : F) : x * 27 = x := by rw [show (27 : F) = 1 + 2 * 13 by norm_num, two_z]; ring
theorem m28 (x : F) : x * 28 = 0 := by rw [show (28 : F) = 2 * 14 by norm_num, two_z]; ring
theorem m29 (x : F) : x * 29 = x := by rw [show (29 : F) = 1 + 2 * 14 by norm_num, two_z]; ring
theorem m30 (x : F) : x * 30 = 0 := by rw [show (30 : F) = 2 * 15 by norm_num, two_z]; ring
theorem m31 (x : F) : x * 31 = x := by rw [show (31 : F) = 1 + 2 * 15 by norm_num, two_z]; ring
theorem m32 (x : F) : x * 32 = 0 := by rw [show (32 : F) = 2 * 16 by norm_num, two_z]; ring
theorem m33 (x : F) : x * 33 = x := by rw [show (33 : F) = 1 + 2 * 16 by norm_num, two_z]; ring
theorem m34 (x : F) : x * 34 = 0 := by rw [show (34 : F) = 2 * 17 by norm_num, two_z]; ring
theorem m35 (x : F) : x * 35 = x := by rw [show (35 : F) = 1 + 2 * 17 by norm_num, two_z]; ring
theorem m36 (x : F) : x * 36 = 0 := by rw [show (36 : F) = 2 * 18 by norm_num, two_z]; ring
theorem m37 (x : F) : x * 37 = x := by rw [show (37 : F) = 1 + 2 * 18 by norm_num, two_z]; ring
theorem m38 (x : F) : x * 38 = 0 := by rw [show (38 : F) = 2 * 19 by norm_num, two_z]; ring
theorem m39 (x : F) : x * 39 = x := by rw [show (39 : F) = 1 + 2 * 19 by norm_num, two_z]; ring
theorem m40 (x : F) : x * 40 = 0 := by rw [show (40 : F) = 2 * 20 by norm_num, two_z]; ring
theorem m41 (x : F) : x * 41 = x := by rw [show (41 : F) = 1 + 2 * 20 by norm_num, two_z]; ring
theorem m42 (x : F) : x * 42 = 0 := by rw [show (42 : F) = 2 * 21 by norm_num, two_z]; ring
theorem m43 (x : F) : x * 43 = x := by rw [show (43 : F) = 1 + 2 * 21 by norm_num, two_z]; ring
theorem m44 (x : F) : x * 44 = 0 := by rw [show (44 : F) = 2 * 22 by norm_num, two_z]; ring
theorem m45 (x : F) : x * 45 = x := by rw [show (45 : F) = 1 + 2 * 22 by norm_num, two_z]; ring
theorem m46 (x : F) : x * 46 = 0 := by rw [show (46 : F) = 2 * 23 by norm_num, two_z]; ring
theorem m47 (x : F) : x * 47 = x := by rw [show (47 : F) = 1 + 2 * 23 by norm_num, two_z]; ring
theorem m48 (x : F) : x * 48 = 0 := by rw [show (48 : F) = 2 * 24 by norm_num, two_z]; ring
theorem m49 (x : F) : x * 49 = x := by rw [show (49 : F) = 1 + 2 * 24 by norm_num, two_z]; ring
theorem m50 (x : F) : x * 50 = 0 := by rw [show (50 : F) = 2 * 25 by norm_num, two_z]; ring
theorem m51 (x : F) : x * 51 = x := by rw [show (51 : F) = 1 + 2 * 25 by norm_num, two_z]; ring
theorem m52 (x : F) : x * 52 = 0 := by rw [show (52 : F) = 2 * 26 by norm_num, two_z]; ring
theorem m53 (x : F) : x * 53 = x := by rw [show (53 : F) = 1 + 2 * 26 by norm_num, two_z]; ring
theorem m54 (x : F) : x * 54 = 0 := by rw [show (54 : F) = 2 * 27 by norm_num, two_z]; ring
theorem m55 (x : F) : x * 55 = x := by rw [show (55 : F) = 1 + 2 * 27 by norm_num, two_z]; ring
theorem m56 (x : F) : x * 56 = 0 := by rw [show (56 : F) = 2 * 28 by norm_num, two_z]; ring
theorem m57 (x : F) : x * 57 = x := by rw [show (57 : F) = 1 + 2 * 28 by norm_num, two_z]; ring
theorem m58 (x : F) : x * 58 = 0 := by rw [show (58 : F) = 2 * 29 by norm_num, two_z]; ring
theorem m59 (x : F) : x * 59 = x := by rw [show (59 : F) = 1 + 2 * 29 by norm_num, two_z]; ring
theorem m60 (x : F) : x * 60 = 0 := by rw [show (60 : F) = 2 * 30 by norm_num, two_z]; ring
theorem m61 (x : F) : x * 61 = x := by rw [show (61 : F) = 1 + 2 * 30 by norm_num, two_z]; ring
theorem m62 (x : F) : x * 62 = 0 := by rw [show (62 : F) = 2 * 31 by norm_num, two_z]; ring
theorem m63 (x : F) : x * 63 = x := by rw [show (63 : F) = 1 + 2 * 31 by norm_num, two_z]; ring
theorem m64 (x : F) : x * 64 = 0 := by rw [show (64 : F) = 2 * 32 by norm_num, two_z]; ring
theorem n2 : (2 : F) = 0 := two_z
theorem n3 : (3 : F) = 1 := by rw [show (3 : F) = 1 + 2 by norm_num, two_z]; ring
theorem n4 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, two_z]; ring
theorem neg (x : F) : -x = x := CharTwo.neg_eq x
theorem sub (x y : F) : x - y = x + y := CharTwo.sub_eq_add x y

end OctonionRank.CharTwoNorm

/-- Close a polynomial identity valid in characteristic two. -/
macro "char2_ring" : tactic =>
  `(tactic| ((try ring_nf); (try simp only [OctonionRank.CharTwoNorm.m2, OctonionRank.CharTwoNorm.m3,
    OctonionRank.CharTwoNorm.m4, OctonionRank.CharTwoNorm.m5, OctonionRank.CharTwoNorm.m6,
    OctonionRank.CharTwoNorm.m7, OctonionRank.CharTwoNorm.m8, OctonionRank.CharTwoNorm.m9,
    OctonionRank.CharTwoNorm.m10, OctonionRank.CharTwoNorm.m11, OctonionRank.CharTwoNorm.m12,
    OctonionRank.CharTwoNorm.m13, OctonionRank.CharTwoNorm.m14, OctonionRank.CharTwoNorm.m15,
    OctonionRank.CharTwoNorm.m16, OctonionRank.CharTwoNorm.m17, OctonionRank.CharTwoNorm.m18, OctonionRank.CharTwoNorm.m19, OctonionRank.CharTwoNorm.m20, OctonionRank.CharTwoNorm.m21, OctonionRank.CharTwoNorm.m22, OctonionRank.CharTwoNorm.m23, OctonionRank.CharTwoNorm.m24, OctonionRank.CharTwoNorm.m25, OctonionRank.CharTwoNorm.m26, OctonionRank.CharTwoNorm.m27, OctonionRank.CharTwoNorm.m28, OctonionRank.CharTwoNorm.m29, OctonionRank.CharTwoNorm.m30, OctonionRank.CharTwoNorm.m31, OctonionRank.CharTwoNorm.m32, OctonionRank.CharTwoNorm.m33, OctonionRank.CharTwoNorm.m34, OctonionRank.CharTwoNorm.m35, OctonionRank.CharTwoNorm.m36, OctonionRank.CharTwoNorm.m37, OctonionRank.CharTwoNorm.m38, OctonionRank.CharTwoNorm.m39, OctonionRank.CharTwoNorm.m40, OctonionRank.CharTwoNorm.m41, OctonionRank.CharTwoNorm.m42, OctonionRank.CharTwoNorm.m43, OctonionRank.CharTwoNorm.m44, OctonionRank.CharTwoNorm.m45, OctonionRank.CharTwoNorm.m46, OctonionRank.CharTwoNorm.m47, OctonionRank.CharTwoNorm.m48, OctonionRank.CharTwoNorm.m49, OctonionRank.CharTwoNorm.m50, OctonionRank.CharTwoNorm.m51, OctonionRank.CharTwoNorm.m52, OctonionRank.CharTwoNorm.m53, OctonionRank.CharTwoNorm.m54, OctonionRank.CharTwoNorm.m55, OctonionRank.CharTwoNorm.m56, OctonionRank.CharTwoNorm.m57, OctonionRank.CharTwoNorm.m58, OctonionRank.CharTwoNorm.m59, OctonionRank.CharTwoNorm.m60, OctonionRank.CharTwoNorm.m61, OctonionRank.CharTwoNorm.m62, OctonionRank.CharTwoNorm.m63, OctonionRank.CharTwoNorm.m64, OctonionRank.CharTwoNorm.n2, OctonionRank.CharTwoNorm.n3,
    OctonionRank.CharTwoNorm.n4, OctonionRank.CharTwoNorm.neg, OctonionRank.CharTwoNorm.sub,
    add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, neg_zero, sub_zero, zero_sub]); (try ring_nf); done))

