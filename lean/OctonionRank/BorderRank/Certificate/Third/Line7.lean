import OctonionRank.BorderRank.Certificate.Third.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p48, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p50, [(3,2)]⟩
private def side0 : SliceTests := ⟨14, ![⟨p48, [(2,1), (3,1), (4,1)]⟩, ⟨p48, [(2,1), (3,1), (4,1)]⟩, ⟨p48, [(2,1), (3,1), (4,1)]⟩, ⟨p51, [(3,2), (4,2)]⟩, ⟨p51, [(3,2), (4,2)]⟩, ⟨p51, [(3,2), (4,2)]⟩, ⟨p51, [(3,2), (4,2)]⟩, ⟨p50, [(3,2)]⟩]⟩
private def side1 : SliceTests := ⟨13, ![⟨p50, [(3,2)]⟩, ⟨p2, [(2,1), (3,1)]⟩, ⟨p2, [(2,1), (3,1)]⟩, ⟨p2, [(2,1), (3,1)]⟩, ⟨p48, [(2,1), (3,1), (4,1)]⟩, ⟨p48, [(2,1), (3,1), (4,1)]⟩, ⟨p2, [(2,1), (3,1)]⟩, ⟨p48, [(2,1), (3,1), (4,1)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := [⟨p2, [(2,1), (3,1)]⟩, ⟨p4, [(2,1), (3,1), (4,1)]⟩, ⟨p6, [(2,1), (3,1), (4,1)]⟩]

theorem line_p48_p50_31 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hL : pairPlane K p48 ≤ E) (hU : E ≤ pairPlane K p50)
    (z : Fin 4 → K) (hx : param (blocks 2 31) z ∈ E)
    (hn : param (blocks 2 31) z ∉ pairPlane K p48) : Fits E := by
  have htested := finish_line 2 31 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p48) + 1; rw [h.dim, dim_p48])
    h.prolong
    (by intro d; cases d; exact bound_p48_0; exact bound_p48_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p50_0.result h _ _ (closure_p50_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p50_1.result h _ _ (closure_p50_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  simp only [finalTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨1, he⟩
  · exact ⟨3, he⟩
  · exact ⟨5, he⟩
end Third

end OctonionRank.BorderApolarity.Certificate
