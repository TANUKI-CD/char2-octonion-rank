import OctonionRank.BorderRank.Certificate.First.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p23, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p26, [(3,2)]⟩
private def side0 : SliceTests := ⟨14, ![⟨p26, [(3,2)]⟩, ⟨p21, [(2,1), (3,1)]⟩, ⟨p21, [(2,1), (3,1)]⟩, ⟨p21, [(2,1), (3,1)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩, ⟨p21, [(2,1), (3,1)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩]⟩
private def side1 : SliceTests := ⟨13, ![⟨p4, [(3,2), (4,2)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩, ⟨p23, [(2,1), (3,1), (4,1)]⟩, ⟨p4, [(3,2), (4,2)]⟩, ⟨p4, [(3,2), (4,2)]⟩, ⟨p26, [(3,2)]⟩, ⟨p4, [(3,2), (4,2)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := [⟨p4, [(3,2), (4,2)]⟩, ⟨p5, [(2,1), (3,1), (4,1)]⟩, ⟨p6, [(2,1), (3,1), (4,1)]⟩]

theorem line_p23_p26_32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hL : pairPlane K p23 ≤ E) (hU : E ≤ pairPlane K p26)
    (z : Fin 4 → K) (hx : param (blocks 0 32) z ∈ E)
    (hn : param (blocks 0 32) z ∉ pairPlane K p23) : Fits E := by
  have htested := finish_line 0 32 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p23) + 1; rw [h.dim, dim_p23])
    h.prolong
    (by intro d; cases d; exact bound_p23_0; exact bound_p23_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p26_0.result h _ _ (closure_p26_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p26_1.result h _ _ (closure_p26_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  simp only [finalTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, he⟩
  · exact ⟨4, he⟩
  · exact ⟨5, he⟩
end First

end OctonionRank.BorderApolarity.Certificate
