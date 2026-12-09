import OctonionRank.BorderRank.Certificate.First.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p36, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p40, [(2,1)]⟩
private def side0 : SliceTests := ⟨12, ![⟨p40, [(2,1)]⟩, ⟨p40, [(2,1)]⟩, ⟨p40, [(2,1)]⟩, ⟨p40, [(2,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p41, [(2,1), (4,1)]⟩, ⟨p42, [(2,1), (3,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩]⟩
private def side1 : SliceTests := ⟨10, ![⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩, ⟨p40, [(2,1)]⟩, ⟨p40, [(2,1)]⟩, ⟨p36, [(2,1), (3,1), (4,1)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := []

theorem line_p36_p40_32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hL : pairPlane K p36 ≤ E) (hU : E ≤ pairPlane K p40)
    (z : Fin 4 → K) (hx : param (blocks 0 32) z ∈ E)
    (hn : param (blocks 0 32) z ∉ pairPlane K p36) : Fits E := by
  have htested := finish_line 0 32 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p36) + 1; rw [h.dim, dim_p36])
    h.prolong
    (by intro d; cases d; exact bound_p36_0; exact bound_p36_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p40_0.result h _ _ (closure_p40_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p40_1.result h _ _ (closure_p40_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  exact (List.not_mem_nil ht).elim
end First

end OctonionRank.BorderApolarity.Certificate
