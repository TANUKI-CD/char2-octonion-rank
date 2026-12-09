import OctonionRank.BorderRank.Certificate.Second.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p44, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p48, [(4,1)]⟩
private def side0 : SliceTests := ⟨10, ![⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p48, [(4,1)]⟩, ⟨p48, [(4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩]⟩
private def side1 : SliceTests := ⟨12, ![⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p44, [(2,1), (3,1), (4,1)]⟩, ⟨p49, [(3,1), (4,1)]⟩, ⟨p50, [(2,1), (4,1)]⟩, ⟨p48, [(4,1)]⟩, ⟨p48, [(4,1)]⟩, ⟨p48, [(4,1)]⟩, ⟨p48, [(4,1)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := []

theorem line_p44_p48_33 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hL : pairPlane K p44 ≤ E) (hU : E ≤ pairPlane K p48)
    (z : Fin 4 → K) (hx : param (blocks 1 33) z ∈ E)
    (hn : param (blocks 1 33) z ∉ pairPlane K p44) : Fits E := by
  have htested := finish_line 1 33 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p44) + 1; rw [h.dim, dim_p44])
    h.prolong
    (by intro d; cases d; exact bound_p44_0; exact bound_p44_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p48_0.result h _ _ (closure_p48_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p48_1.result h _ _ (closure_p48_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  exact (List.not_mem_nil ht).elim
end Second

end OctonionRank.BorderApolarity.Certificate
