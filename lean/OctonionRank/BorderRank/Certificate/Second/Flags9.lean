import OctonionRank.BorderRank.Certificate.Second.Flags10

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p7 : List Branch := [⟨37,p9⟩, ⟨38,p8⟩]
private theorem cert_p7 : flagCheck 1 p7 cases_p7 246918116442271807267491436683536692650339544371285797890915841844543539214592566217723170970559623551714554741112055472905760583887643392637388457250532271384847017343916096902832108986807520742707156029642743367599895270694291599283614536579294545413837647421356425101673312831408291846209273037044219817441726247515548367230129153833597379072965067484687940304737663699912290972201365012625 = true := by decide +kernel

theorem from_p7 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p7 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p7 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p7] at hd; omega
  apply via_flag h.invariant p7 hno cases_p7 246918116442271807267491436683536692650339544371285797890915841844543539214592566217723170970559623551714554741112055472905760583887643392637388457250532271384847017343916096902832108986807520742707156029642743367599895270694291599283614536579294545413837647421356425101673312831408291846209273037044219817441726247515548367230129153833597379072965067484687940304737663699912290972201365012625 cert_p7
  intro b hb z hx hn hq
  simp only [cases_p7, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p9 h (fill (space_le pairIndex (by decide : refines p7 p9 = true)) hLE (by rw [dim_p9, dim_p7]) hq hx hn)
  · exact from_p8 h (fill (space_le pairIndex (by decide : refines p7 p8 = true)) hLE (by rw [dim_p8, dim_p7]) hq hx hn)

end Second

end OctonionRank.BorderApolarity.Certificate
