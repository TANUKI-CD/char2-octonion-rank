import OctonionRank.BorderRank.Certificate.First.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p34, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p47, [(4,3)]⟩
private def side0 : SliceTests := ⟨11, ![⟨p47, [(4,3)]⟩, ⟨p47, [(4,3)]⟩, ⟨p44, [(2,1), (4,3)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩]⟩
private def side1 : SliceTests := ⟨11, ![⟨p46, [(3,2), (4,2)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p34, [(2,1), (3,1), (4,1)]⟩, ⟨p47, [(4,3)]⟩, ⟨p47, [(4,3)]⟩, ⟨p47, [(4,3)]⟩, ⟨p46, [(3,2), (4,2)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := [⟨p3, [(2,1), (3,1), (4,1)]⟩, ⟨p6, [(2,1), (3,1), (4,1)]⟩]

theorem line_p34_p47_32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hL : pairPlane K p34 ≤ E) (hU : E ≤ pairPlane K p47)
    (z : Fin 4 → K) (hx : param (blocks 0 32) z ∈ E)
    (hn : param (blocks 0 32) z ∉ pairPlane K p34) : Fits E := by
  have htested := finish_line 0 32 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p34) + 1; rw [h.dim, dim_p34])
    h.prolong
    (by intro d; cases d; exact bound_p34_0; exact bound_p34_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p47_0.result h _ _ (closure_p47_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p47_1.result h _ _ (closure_p47_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  simp only [finalTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨2, he⟩
  · exact ⟨5, he⟩
end First

end OctonionRank.BorderApolarity.Certificate
