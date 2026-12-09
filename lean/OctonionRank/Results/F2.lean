import OctonionRank.Certificates.F2Witness
import Mathlib.Data.ZMod.Basic

namespace OctonionRank

open scoped BigOperators
open Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The stored 19-term witness, with all 512 equalities checked in the kernel. -/
def f2Decomposition : Decomposition (zornTensor : Tensor 8 8 8 (ZMod 2)) 19 where
  a t i := (f2A t i : ZMod 2)
  b t j := (f2B t j : ZMod 2)
  c t o := (f2C t o : ZMod 2)
  coefficients := by decide

theorem rank_F2_le_19 : tensorRank (zornTensor : Tensor 8 8 8 (ZMod 2)) ≤ 19 :=
  tensorRank_le f2Decomposition

/-- Exact statement of Theorem 1.1. This proposition is not an assertion of a proof. -/
def F2RankClaim : Prop := tensorRank (zornTensor : Tensor 8 8 8 (ZMod 2)) = 19

end OctonionRank
