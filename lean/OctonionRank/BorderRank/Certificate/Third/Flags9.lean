import OctonionRank.BorderRank.Certificate.Third.Flags10

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p7 : List Branch := [⟨35,p9⟩, ⟨38,p8⟩]
private theorem cert_p7 : flagCheck 2 p7 cases_p7 9093392953626615264911434788279871403765524840684202600623439787605642184813854152571432728017001630061836768231224488779279508191303388579977856178971217955547619445601211763128077477881513336228059500885526615258044603303181604474245090246753102999941087005500136502177582167643820599909684558420211591895926806110577612479555387775362922278502999850086135329589046550712731532531988197909817341247493 = true := by decide +kernel

theorem from_p7 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p7 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p7 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p7] at hd; omega
  apply via_flag h.invariant p7 hno cases_p7 9093392953626615264911434788279871403765524840684202600623439787605642184813854152571432728017001630061836768231224488779279508191303388579977856178971217955547619445601211763128077477881513336228059500885526615258044603303181604474245090246753102999941087005500136502177582167643820599909684558420211591895926806110577612479555387775362922278502999850086135329589046550712731532531988197909817341247493 cert_p7
  intro b hb z hx hn hq
  simp only [cases_p7, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p9 h (fill (space_le pairIndex (by decide : refines p7 p9 = true)) hLE (by rw [dim_p9, dim_p7]) hq hx hn)
  · exact from_p8 h (fill (space_le pairIndex (by decide : refines p7 p8 = true)) hLE (by rw [dim_p8, dim_p7]) hq hx hn)

end Third

end OctonionRank.BorderApolarity.Certificate
