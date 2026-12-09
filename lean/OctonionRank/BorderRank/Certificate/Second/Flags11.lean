import OctonionRank.BorderRank.Certificate.Second.Flags12

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p10 : List Branch := [⟨34,p13⟩, ⟨35,p52⟩, ⟨36,p53⟩]
private theorem cert_p10 : flagCheck 1 p10 cases_p10 256052161582655039100446712648026534783185634095015324402262130833519773167840700103239026814957140739756484618547972230982036370958293264177008118784250785311489098440696117615829850191886038510411559828325795770496212523979892074062742280873138356945954091675947937171018351211998789269096004925116124309552236445031873197892097531363760428539804315558367807406225 = true := by decide +kernel

theorem from_p10 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p10 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p10 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p10] at hd; omega
  apply via_flag h.invariant p10 hno cases_p10 256052161582655039100446712648026534783185634095015324402262130833519773167840700103239026814957140739756484618547972230982036370958293264177008118784250785311489098440696117615829850191886038510411559828325795770496212523979892074062742280873138356945954091675947937171018351211998789269096004925116124309552236445031873197892097531363760428539804315558367807406225 cert_p10
  intro b hb z hx hn hq
  simp only [cases_p10, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p13 h (fill (space_le pairIndex (by decide : refines p10 p13 = true)) hLE (by rw [dim_p13, dim_p10]) hq hx hn)
  · exact from_p52 h (fill (space_le pairIndex (by decide : refines p10 p52 = true)) hLE (by rw [dim_p52, dim_p10]) hq hx hn)
  · exact from_p53 h (fill (space_le pairIndex (by decide : refines p10 p53 = true)) hLE (by rw [dim_p53, dim_p10]) hq hx hn)

private def cases_p11 : List Branch := [⟨25,p14⟩, ⟨33,p12⟩, ⟨38,p13⟩]
private theorem cert_p11 : flagCheck 1 p11 cases_p11 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679608929188675996136236353955810736034531684881711783167640461354529808426680279272558988933922719289147544353043658414290783482271683592624118760838310213318627753368663309745627879807302500967875822798197291750203532035146114551620900053121468372010548479614198984212625 = true := by decide +kernel

theorem from_p11 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p11 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p11 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p11] at hd; omega
  apply via_flag h.invariant p11 hno cases_p11 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679608929188675996136236353955810736034531684881711783167640461354529808426680279272558988933922719289147544353043658414290783482271683592624118760838310213318627753368663309745627879807302500967875822798197291750203532035146114551620900053121468372010548479614198984212625 cert_p11
  intro b hb z hx hn hq
  simp only [cases_p11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p14 h (fill (space_le pairIndex (by decide : refines p11 p14 = true)) hLE (by rw [dim_p14, dim_p11]) hq hx hn)
  · exact from_p12 h (fill (space_le pairIndex (by decide : refines p11 p12 = true)) hLE (by rw [dim_p12, dim_p11]) hq hx hn)
  · exact from_p13 h (fill (space_le pairIndex (by decide : refines p11 p13 = true)) hLE (by rw [dim_p13, dim_p11]) hq hx hn)

private def cases_p81 : List Branch := [⟨26,p82⟩, ⟨33,p83⟩, ⟨37,p52⟩]
private theorem cert_p81 : flagCheck 1 p81 cases_p81 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650235651682060109329811731670992777066157833509602872212771349054648734321019263546797316383254457970635012355197467615776649147226371380107590643799398072601638079781757387342391690387571540443007135305383485472707973533205414455073658418608296137470342323913257539076241 = true := by decide +kernel

theorem from_p81 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p81 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p81 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p81] at hd; omega
  apply via_flag h.invariant p81 hno cases_p81 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650235651682060109329811731670992777066157833509602872212771349054648734321019263546797316383254457970635012355197467615776649147226371380107590643799398072601638079781757387342391690387571540443007135305383485472707973533205414455073658418608296137470342323913257539076241 cert_p81
  intro b hb z hx hn hq
  simp only [cases_p81, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p82 h (fill (space_le pairIndex (by decide : refines p81 p82 = true)) hLE (by rw [dim_p82, dim_p81]) hq hx hn)
  · exact from_p83 h (fill (space_le pairIndex (by decide : refines p81 p83 = true)) hLE (by rw [dim_p83, dim_p81]) hq hx hn)
  · exact from_p52 h (fill (space_le pairIndex (by decide : refines p81 p52 = true)) hLE (by rw [dim_p52, dim_p81]) hq hx hn)

end Second

end OctonionRank.BorderApolarity.Certificate
