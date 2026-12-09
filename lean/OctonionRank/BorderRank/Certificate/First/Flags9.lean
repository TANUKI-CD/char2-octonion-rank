import OctonionRank.BorderRank.Certificate.First.Flags10

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p7 : List Branch := [⟨35,p9⟩, ⟨38,p8⟩]
private theorem cert_p7 : flagCheck 0 p7 cases_p7 6562242337771061820128438304488116269138305082321072782456586006273032373060630127923277365344955499296192228131953871895595728409655951923550664131476581634578429315356730570605678154068594094773063290702661335993010362952704909413664014185427093670272851471816557083197975068688073148445401503349524513365484866561627679630483811127501482564378220956220157313983641483365312297276602593543927032184868 = true := by decide +kernel

theorem from_p7 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p7 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p7 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p7] at hd; omega
  apply via_flag h.invariant p7 hno cases_p7 6562242337771061820128438304488116269138305082321072782456586006273032373060630127923277365344955499296192228131953871895595728409655951923550664131476581634578429315356730570605678154068594094773063290702661335993010362952704909413664014185427093670272851471816557083197975068688073148445401503349524513365484866561627679630483811127501482564378220956220157313983641483365312297276602593543927032184868 cert_p7
  intro b hb z hx hn hq
  simp only [cases_p7, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p9 h (fill (space_le pairIndex (by decide : refines p7 p9 = true)) hLE (by rw [dim_p9, dim_p7]) hq hx hn)
  · exact from_p8 h (fill (space_le pairIndex (by decide : refines p7 p8 = true)) hLE (by rw [dim_p8, dim_p7]) hq hx hn)

end First

end OctonionRank.BorderApolarity.Certificate
