import OctonionRank.BorderRank.Certificate.Third.Rational

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def low : ColorTest := ⟨p29, [(2,1), (3,1), (4,1)]⟩
private def upper : ColorTest := ⟨p31, [(3,2)]⟩
private def side0 : SliceTests := ⟨13, ![⟨p29, [(2,1), (3,1), (4,1)]⟩, ⟨p29, [(2,1), (3,1), (4,1)]⟩, ⟨p29, [(2,1), (3,1), (4,1)]⟩, ⟨p3, [(3,2), (4,2)]⟩, ⟨p3, [(3,2), (4,2)]⟩, ⟨p3, [(3,2), (4,2)]⟩, ⟨p3, [(3,2), (4,2)]⟩, ⟨p31, [(3,2)]⟩]⟩
private def side1 : SliceTests := ⟨14, ![⟨p31, [(3,2)]⟩, ⟨p22, [(2,1), (3,1)]⟩, ⟨p22, [(2,1), (3,1)]⟩, ⟨p22, [(2,1), (3,1)]⟩, ⟨p29, [(2,1), (3,1), (4,1)]⟩, ⟨p29, [(2,1), (3,1), (4,1)]⟩, ⟨p22, [(2,1), (3,1)]⟩, ⟨p29, [(2,1), (3,1), (4,1)]⟩]⟩
private def sides (s : Bool) := if s then side1 else side0
private def finalTests : List ColorTest := [⟨p3, [(3,2), (4,2)]⟩, ⟨p5, [(2,1), (3,1), (4,1)]⟩, ⟨p6, [(2,1), (3,1), (4,1)]⟩]

theorem line_p29_p31_31 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hL : pairPlane K p29 ≤ E) (hU : E ≤ pairPlane K p31)
    (z : Fin 4 → K) (hx : param (blocks 2 31) z ∈ E)
    (hn : param (blocks 2 31) z ∉ pairPlane K p29) : Fits E := by
  have htested := finish_line 2 31 low upper sides finalTests (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU
    (by change finrank K E = finrank K (pairPlane K p29) + 1; rw [h.dim, dim_p29])
    h.prolong
    (by intro d; cases d; exact bound_p29_0; exact bound_p29_1)
    (by intro d h; apply space_le; revert d h; decide +kernel)
    (by intro d x hx h; cases d
        · apply sliceCheck_sound path_p31_0.result h _ _ (closure_p31_0 hx)
          revert h; decide +kernel
        · apply sliceCheck_sound path_p31_1.result h _ _ (closure_p31_1 hx)
          revert h; decide +kernel
    ) z hx hn
  obtain ⟨t, ht, he⟩ := htested
  simp only [finalTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, he⟩
  · exact ⟨4, he⟩
  · exact ⟨5, he⟩
end Third

end OctonionRank.BorderApolarity.Certificate
