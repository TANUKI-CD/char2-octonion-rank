import OctonionRank.BorderRank.Certificate.Third.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p67, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p68, [(4,2)]⟩
private def side0 : SliceTests := ⟨12, ![⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p69, [(2,1), (4,1)]⟩, ⟨p68, [(4,2)]⟩, ⟨p68, [(4,2)]⟩, ⟨p68, [(4,2)]⟩, ⟨p70, [(3,2), (4,2)]⟩, ⟨p68, [(4,2)]⟩]⟩
private def side1 : SliceTests := ⟨10, ![⟨p68, [(4,2)]⟩, ⟨p68, [(4,2)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩, ⟨p67, [(2,1), (3,1), (4,1)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := []

theorem line_p67_p68_31 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hL : pairPlane K p67 ≤ E) (hU : E ≤ pairPlane K p68)
    (z : Fin 4 → K) (hx : param (blocks 2 31) z ∈ E)
    (hn : param (blocks 2 31) z ∉ pairPlane K p67) : Fits E := by
  have htested := finish_line 2 31 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p67) + 1; rw [h.dim, dim_p67])
    h.prolong
    (by intro d; cases d; exact bound_p67_0; exact bound_p67_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p68_0.result h _ _ (closure_p68_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p68_1.result h _ _ (closure_p68_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  exact (List.not_mem_nil ht).elim
end Third

end OctonionRank.BorderApolarity.Certificate
