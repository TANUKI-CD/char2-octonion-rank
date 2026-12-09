import OctonionRank.BorderRank.Certificate.First.Flags14

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p15 : List Branch := [⟨29,p17⟩, ⟨38,p18⟩]
private theorem cert_p15 : flagCheck 0 p15 cases_p15 6562242337771061820128438304488116269138304750223954806202710623713148961765727356476953193664050586598888130906831092781484020576308344884988573823670686162317274512124316845894829427036173860810689689250341419085134435045110431326260654072952864621728615001225622865384030094669369511944357771716056873486820542539222974447674932514355285148170347923418546540431563603982473353215277891195520879165476 = true := by decide +kernel

theorem from_p15 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p15 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p15 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p15] at hd; omega
  apply via_flag h.invariant p15 hno cases_p15 6562242337771061820128438304488116269138304750223954806202710623713148961765727356476953193664050586598888130906831092781484020576308344884988573823670686162317274512124316845894829427036173860810689689250341419085134435045110431326260654072952864621728615001225622865384030094669369511944357771716056873486820542539222974447674932514355285148170347923418546540431563603982473353215277891195520879165476 cert_p15
  intro b hb z hx hn hq
  simp only [cases_p15, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p17 h (fill (space_le pairIndex (by decide : refines p15 p17 = true)) hLE (by rw [dim_p17, dim_p15]) hq hx hn)
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p15 p18 = true)) hLE (by rw [dim_p18, dim_p15]) hq hx hn)

private def cases_p16 : List Branch := [⟨32,p18⟩, ⟨34,p24⟩, ⟨37,p23⟩]
private theorem cert_p16 : flagCheck 0 p16 cases_p16 268745132257953266943822704737088287684326234978859473656630761164224649440507368787112555305362348448020100071740992226811061132811186795134079949534428103994009111009296803684296175180971925920430189285223494456140815167382737253780681058042725580045655856578859415717331826897488902412993677373116815855792330198049284484356933619337567188965672419659315030994642378352942312039776063062052 = true := by decide +kernel

theorem from_p16 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p16 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p16 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p16] at hd; omega
  apply via_flag h.invariant p16 hno cases_p16 268745132257953266943822704737088287684326234978859473656630761164224649440507368787112555305362348448020100071740992226811061132811186795134079949534428103994009111009296803684296175180971925920430189285223494456140815167382737253780681058042725580045655856578859415717331826897488902412993677373116815855792330198049284484356933619337567188965672419659315030994642378352942312039776063062052 cert_p16
  intro b hb z hx hn hq
  simp only [cases_p16, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p16 p18 = true)) hLE (by rw [dim_p18, dim_p16]) hq hx hn)
  · exact from_p24 h (fill (space_le pairIndex (by decide : refines p16 p24 = true)) hLE (by rw [dim_p24, dim_p16]) hq hx hn)
  · exact from_p23 h (fill (space_le pairIndex (by decide : refines p16 p23 = true)) hLE (by rw [dim_p23, dim_p16]) hq hx hn)

private def cases_p27 : List Branch := [⟨31,p18⟩, ⟨34,p29⟩, ⟨37,p28⟩]
private theorem cert_p27 : flagCheck 0 p27 cases_p27 268745132257953266943822704737088287684326234978859473656630761164224648992783954798706393740904496356680327178363069093029967984739230213422623051832013480826866247274660242684972228912084188199309959214777509050183038942728564582501092731115850289288483741457766329946113402846650254065543079797381042345154347421192298502884035059370367885684503291215453428777743787974742231414024467120164 = true := by decide +kernel

theorem from_p27 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p27 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p27 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p27] at hd; omega
  apply via_flag h.invariant p27 hno cases_p27 268745132257953266943822704737088287684326234978859473656630761164224648992783954798706393740904496356680327178363069093029967984739230213422623051832013480826866247274660242684972228912084188199309959214777509050183038942728564582501092731115850289288483741457766329946113402846650254065543079797381042345154347421192298502884035059370367885684503291215453428777743787974742231414024467120164 cert_p27
  intro b hb z hx hn hq
  simp only [cases_p27, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p27 p18 = true)) hLE (by rw [dim_p18, dim_p27]) hq hx hn)
  · exact from_p29 h (fill (space_le pairIndex (by decide : refines p27 p29 = true)) hLE (by rw [dim_p29, dim_p27]) hq hx hn)
  · exact from_p28 h (fill (space_le pairIndex (by decide : refines p27 p28 = true)) hLE (by rw [dim_p28, dim_p27]) hq hx hn)

private def cases_p32_p1 : List Branch := [⟨31,p23⟩, ⟨34,p34⟩, ⟨36,p48⟩]
private theorem cert_p32_p1 : flagCheck 0 p1 cases_p32_p1 4771441544442071418820469782322187346064494270083304336932997584297653762222536092177044684864631467547823577268140204368147679237093427180826289793168467453465323315288375231193394665455588887023740621556148001768888494117675308064544966647296670548549382565314600723785616241519602371941592819609149931506460409370567632751849418605174848755859492 = true := by decide +kernel

private theorem after_p32_p1 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p32 ≤ E) (hno : ¬ E ≤ pairPlane K p1) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 0 32) z₀ ∈ E) (hn₀ : param (blocks 0 32) z₀ ∉ pairPlane K p32)
    (ht₀ : param (blocks 0 32) z₀ ∈ pairPlane K p1) : Fits E := by
  apply via_flag h.invariant p1 hno cases_p32_p1 4771441544442071418820469782322187346064494270083304336932997584297653762222536092177044684864631467547823577268140204368147679237093427180826289793168467453465323315288375231193394665455588887023740621556148001768888494117675308064544966647296670548549382565314600723785616241519602371941592819609149931506460409370567632751849418605174848755859492 cert_p32_p1
  intro b hb z hx hn hq
  simp only [cases_p32_p1, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 0 31) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p23 ≤ E := fill (space_le pairIndex (by decide : refines p32 p23 = true)) hLE (by rw [dim_p23, dim_p32]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p23 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p23 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p23, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p26 := fill hL (space_le pairIndex (by decide : refines p23 p26 = true)) (by rw [h.dim, dim_p23])
      hx₀ ((space_le pairIndex (by decide : refines p1 p26 = true)) ht₀) hnot
    exact line_p23_p26_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 34) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p34 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p34, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p49 := fill hL (space_le pairIndex (by decide : refines p34 p49 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p1 p49 = true)) ht₀) hnot
    exact line_p34_p49_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 36) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p48 ≤ E := fill (space_le pairIndex (by decide : refines p32 p48 = true)) hLE (by rw [dim_p48, dim_p32]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p48 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p48 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p48, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p50 := fill hL (space_le pairIndex (by decide : refines p48 p50 = true)) (by rw [h.dim, dim_p48])
      hx₀ ((space_le pairIndex (by decide : refines p1 p50 = true)) ht₀) hnot
    exact line_p48_p50_32 h hL hU z₀ hx₀ hnot

private def cases_p32 : List Branch := [⟨31,p23⟩, ⟨32,p1⟩, ⟨34,p34⟩, ⟨36,p48⟩]
private theorem cert_p32 : flagCheck 0 p32 cases_p32 4771441544442071418820469782322187346064494270083304336893080778106959365989408637916307913543282442339114426438089259519403441399714145865127130483315753431678474378404525326313945905687717013808957185590451373362488380658653594534194212218409410804896315430423722243919000032417184964163815714240189048356317991233052511919002248700567968557301796 = true := by decide +kernel

theorem from_p32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p32 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p32 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p32] at hd; omega
  apply via_flag h.invariant p32 hno cases_p32 4771441544442071418820469782322187346064494270083304336893080778106959365989408637916307913543282442339114426438089259519403441399714145865127130483315753431678474378404525326313945905687717013808957185590451373362488380658653594534194212218409410804896315430423722243919000032417184964163815714240189048356317991233052511919002248700567968557301796 cert_p32
  intro b hb z hx hn hq
  simp only [cases_p32, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact from_p23 h (fill (space_le pairIndex (by decide : refines p32 p23 = true)) hLE (by rw [dim_p23, dim_p32]) hq hx hn)
  · by_cases hsub : E ≤ pairPlane K p1
    · exact rational_p1 h hsub
    · exact after_p32_p1 h hLE hsub z hx hn hq
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hn)
  · exact from_p48 h (fill (space_le pairIndex (by decide : refines p32 p48 = true)) hLE (by rw [dim_p48, dim_p32]) hq hx hn)

private def cases_p33_p30 : List Branch := [⟨29,p35⟩, ⟨30,p36⟩, ⟨31,p24⟩, ⟨37,p34⟩]
private theorem cert_p33_p30 : flagCheck 0 p30 cases_p33_p30 268745132257953266943822704737088287684323792000788719316064326076606006586400821709666653545709590490298668482903500515071672069213353673367777132283574015702458901349890522498324575193483073280218855138765680828191260445111607685386661743063818334608511687507277160229294840255353516286133028762492544270429072036621458668918030741580241990907023917707083697899162824738472642758648335958052 = true := by decide +kernel

private theorem after_p33_p30 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p33 ≤ E) (hno : ¬ E ≤ pairPlane K p30) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 0 32) z₀ ∈ E) (hn₀ : param (blocks 0 32) z₀ ∉ pairPlane K p33)
    (ht₀ : param (blocks 0 32) z₀ ∈ pairPlane K p30) : Fits E := by
  apply via_flag h.invariant p30 hno cases_p33_p30 268745132257953266943822704737088287684323792000788719316064326076606006586400821709666653545709590490298668482903500515071672069213353673367777132283574015702458901349890522498324575193483073280218855138765680828191260445111607685386661743063818334608511687507277160229294840255353516286133028762492544270429072036621458668918030741580241990907023917707083697899162824738472642758648335958052 cert_p33_p30
  intro b hb z hx hn hq
  simp only [cases_p33_p30, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 0 29) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p30 = true)) hy)
    have hL : pairPlane K p35 ≤ E := fill (space_le pairIndex (by decide : refines p33 p35 = true)) hLE (by rw [dim_p35, dim_p33]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p35 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p35 = true)) (space_le pairIndex (by decide : refines p33 p30 = true)) (by rw [dim_p35, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p37 := fill hL (space_le pairIndex (by decide : refines p35 p37 = true)) (by rw [h.dim, dim_p35])
      hx₀ ((space_le pairIndex (by decide : refines p30 p37 = true)) ht₀) hnot
    exact line_p35_p37_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 30) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p30 = true)) hy)
    have hL : pairPlane K p36 ≤ E := fill (space_le pairIndex (by decide : refines p33 p36 = true)) hLE (by rw [dim_p36, dim_p33]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p36 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p36 = true)) (space_le pairIndex (by decide : refines p33 p30 = true)) (by rw [dim_p36, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p40 := fill hL (space_le pairIndex (by decide : refines p36 p40 = true)) (by rw [h.dim, dim_p36])
      hx₀ ((space_le pairIndex (by decide : refines p30 p40 = true)) ht₀) hnot
    exact line_p36_p40_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 31) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p30 = true)) hy)
    have hL : pairPlane K p24 ≤ E := fill (space_le pairIndex (by decide : refines p33 p24 = true)) hLE (by rw [dim_p24, dim_p33]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p24 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p24 = true)) (space_le pairIndex (by decide : refines p33 p30 = true)) (by rw [dim_p24, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p25 := fill hL (space_le pairIndex (by decide : refines p24 p25 = true)) (by rw [h.dim, dim_p24])
      hx₀ ((space_le pairIndex (by decide : refines p30 p25 = true)) ht₀) hnot
    exact line_p24_p25_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 37) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p30 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p33 p34 = true)) hLE (by rw [dim_p34, dim_p33]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p34 = true)) (space_le pairIndex (by decide : refines p33 p30 = true)) (by rw [dim_p34, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p43 := fill hL (space_le pairIndex (by decide : refines p34 p43 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p30 p43 = true)) ht₀) hnot
    exact line_p34_p43_32 h hL hU z₀ hx₀ hnot

private def cases_p33 : List Branch := [⟨31,p24⟩, ⟨32,p30⟩, ⟨37,p34⟩]
private theorem cert_p33 : flagCheck 0 p33 cases_p33 268745132257953266943822704737088287684323792000788719316064326078549078792878105150848735689153627753282934929311884364582429104540995936661125126265786980369583447759702575961259857188760060747762560543984920000060725950426808553346189824174744593248587230386181133387526550620444460067830745877292133426584370213075524501805838416776950437070347986969085598201423969789405432934829624655908 = true := by decide +kernel

theorem from_p33 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p33 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p33 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p33] at hd; omega
  apply via_flag h.invariant p33 hno cases_p33 268745132257953266943822704737088287684323792000788719316064326078549078792878105150848735689153627753282934929311884364582429104540995936661125126265786980369583447759702575961259857188760060747762560543984920000060725950426808553346189824174744593248587230386181133387526550620444460067830745877292133426584370213075524501805838416776950437070347986969085598201423969789405432934829624655908 cert_p33
  intro b hb z hx hn hq
  simp only [cases_p33, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p24 h (fill (space_le pairIndex (by decide : refines p33 p24 = true)) hLE (by rw [dim_p24, dim_p33]) hq hx hn)
  · by_cases hsub : E ≤ pairPlane K p30
    · exact rational_p30 h hsub
    · exact after_p33_p30 h hLE hsub z hx hn hq
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p33 p34 = true)) hLE (by rw [dim_p34, dim_p33]) hq hx hn)

private def cases_p54 : List Branch := [⟨29,p56⟩, ⟨33,p58⟩, ⟨37,p57⟩]
private theorem cert_p54 : flagCheck 0 p54 cases_p54 268745132257953266943822704737088287684328521355771846500086870506513425884730821332706052816958307470118030136385999320210752299710514009228995433712493128553673101489050944069290976296053740558982957797406000277334387718427577079562125544991989859908532639523687647244653796741026423499664229360909401361588833856565290604884082395818635830088377958952533787763542848385975397117273606979620 = true := by decide +kernel

theorem from_p54 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p54 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p54 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p54] at hd; omega
  apply via_flag h.invariant p54 hno cases_p54 268745132257953266943822704737088287684328521355771846500086870506513425884730821332706052816958307470118030136385999320210752299710514009228995433712493128553673101489050944069290976296053740558982957797406000277334387718427577079562125544991989859908532639523687647244653796741026423499664229360909401361588833856565290604884082395818635830088377958952533787763542848385975397117273606979620 cert_p54
  intro b hb z hx hn hq
  simp only [cases_p54, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p56 h (fill (space_le pairIndex (by decide : refines p54 p56 = true)) hLE (by rw [dim_p56, dim_p54]) hq hx hn)
  · exact from_p58 h (fill (space_le pairIndex (by decide : refines p54 p58 = true)) hLE (by rw [dim_p58, dim_p54]) hq hx hn)
  · exact from_p57 h (fill (space_le pairIndex (by decide : refines p54 p57 = true)) hLE (by rw [dim_p57, dim_p54]) hq hx hn)

private def cases_p55_p62 : List Branch := [⟨19,p67⟩, ⟨29,p66⟩, ⟨33,p34⟩, ⟨36,p65⟩]
private theorem cert_p55_p62 : flagCheck 0 p62 cases_p55_p62 9237021451611295012938375651682907051405233857587231179286105404479994540794562321309155596016549499719811981124225110403059724506012000585699290964805749037394635499617846097573309166318742309418534459048615204479300800809890296499478150306638365903455005748109869041846733852838302387053944937000709381308765834405989986911370064187103522800533540 = true := by decide +kernel

private theorem after_p55_p62 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p55 ≤ E) (hno : ¬ E ≤ pairPlane K p62) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 0 32) z₀ ∈ E) (hn₀ : param (blocks 0 32) z₀ ∉ pairPlane K p55)
    (ht₀ : param (blocks 0 32) z₀ ∈ pairPlane K p62) : Fits E := by
  apply via_flag h.invariant p62 hno cases_p55_p62 9237021451611295012938375651682907051405233857587231179286105404479994540794562321309155596016549499719811981124225110403059724506012000585699290964805749037394635499617846097573309166318742309418534459048615204479300800809890296499478150306638365903455005748109869041846733852838302387053944937000709381308765834405989986911370064187103522800533540 cert_p55_p62
  intro b hb z hx hn hq
  simp only [cases_p55_p62, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 0 19) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p67 ≤ E := fill (space_le pairIndex (by decide : refines p55 p67 = true)) hLE (by rw [dim_p67, dim_p55]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p67 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p67 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p67, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p68 := fill hL (space_le pairIndex (by decide : refines p67 p68 = true)) (by rw [h.dim, dim_p67])
      hx₀ ((space_le pairIndex (by decide : refines p62 p68 = true)) ht₀) hnot
    exact line_p67_p68_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 29) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p66 ≤ E := fill (space_le pairIndex (by decide : refines p55 p66 = true)) hLE (by rw [dim_p66, dim_p55]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p66 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p66 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p66, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p71 := fill hL (space_le pairIndex (by decide : refines p66 p71 = true)) (by rw [h.dim, dim_p66])
      hx₀ ((space_le pairIndex (by decide : refines p62 p71 = true)) ht₀) hnot
    exact line_p66_p71_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 33) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p55 p34 = true)) hLE (by rw [dim_p34, dim_p55]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p34 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p34, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p47 := fill hL (space_le pairIndex (by decide : refines p34 p47 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p62 p47 = true)) ht₀) hnot
    exact line_p34_p47_32 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 0 36) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p65 ≤ E := fill (space_le pairIndex (by decide : refines p55 p65 = true)) hLE (by rw [dim_p65, dim_p55]) hq hx hnotL
    have hnot : param (blocks 0 32) z₀ ∉ pairPlane K p65 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p65 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p65, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p73 := fill hL (space_le pairIndex (by decide : refines p65 p73 = true)) (by rw [h.dim, dim_p65])
      hx₀ ((space_le pairIndex (by decide : refines p62 p73 = true)) ht₀) hnot
    exact line_p65_p73_32 h hL hU z₀ hx₀ hnot

private def cases_p55 : List Branch := [⟨32,p62⟩, ⟨33,p34⟩, ⟨36,p65⟩]
private theorem cert_p55 : flagCheck 0 p55 cases_p55 9237021451611295012938362708513422485030657424699983598975260244030583123015977806927244267693975286924665573999884539300951767566167114514799795055977903860242844036164874396480835976378381868659311991896684931307653989308744147562848622264845661258036393025529001847358337983021570898415562873727918920451483888926262049717647957942353361746526244 = true := by decide +kernel

theorem from_p55 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p55 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p55 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p55] at hd; omega
  apply via_flag h.invariant p55 hno cases_p55 9237021451611295012938362708513422485030657424699983598975260244030583123015977806927244267693975286924665573999884539300951767566167114514799795055977903860242844036164874396480835976378381868659311991896684931307653989308744147562848622264845661258036393025529001847358337983021570898415562873727918920451483888926262049717647957942353361746526244 cert_p55
  intro b hb z hx hn hq
  simp only [cases_p55, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · by_cases hsub : E ≤ pairPlane K p62
    · exact rational_p62 h hsub
    · exact after_p55_p62 h hLE hsub z hx hn hq
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p55 p34 = true)) hLE (by rw [dim_p34, dim_p55]) hq hx hn)
  · exact from_p65 h (fill (space_le pairIndex (by decide : refines p55 p65 = true)) hLE (by rw [dim_p65, dim_p55]) hq hx hn)

private def cases_p75 : List Branch := [⟨33,p79⟩, ⟨34,p78⟩, ⟨36,p77⟩]
private theorem cert_p75 : flagCheck 0 p75 cases_p75 4734126424671626093963248421186244555495871775154323861437057490030487815591595874077683564758398907578816888591232900730197165351738183635911617189348809135247963520817240491061506829090461555613509442584885028433878183163489845906412688056314190385518908354071576767007653082485069432988446877463329489697971234810791388457770968315671923546493288484 = true := by decide +kernel

theorem from_p75 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p75 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p75 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p75] at hd; omega
  apply via_flag h.invariant p75 hno cases_p75 4734126424671626093963248421186244555495871775154323861437057490030487815591595874077683564758398907578816888591232900730197165351738183635911617189348809135247963520817240491061506829090461555613509442584885028433878183163489845906412688056314190385518908354071576767007653082485069432988446877463329489697971234810791388457770968315671923546493288484 cert_p75
  intro b hb z hx hn hq
  simp only [cases_p75, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p79 h (fill (space_le pairIndex (by decide : refines p75 p79 = true)) hLE (by rw [dim_p79, dim_p75]) hq hx hn)
  · exact from_p78 h (fill (space_le pairIndex (by decide : refines p75 p78 = true)) hLE (by rw [dim_p78, dim_p75]) hq hx hn)
  · exact from_p77 h (fill (space_le pairIndex (by decide : refines p75 p77 = true)) hLE (by rw [dim_p77, dim_p75]) hq hx hn)

private def cases_p76 : List Branch := [⟨32,p77⟩, ⟨33,p48⟩, ⟨34,p65⟩]
private theorem cert_p76 : flagCheck 0 p76 cases_p76 4734126424671626093963248421186246711767820796603788545970225360141122426752722363847099014595819061553545637682481251990559681227083375554303316146638216726217889400111094510089280905897175486155191014475502386738589969156604861068752533696524708015608050304936874459110572996758330742279787697733650674248719830766173521581165913211548337085307944996 = true := by decide +kernel

theorem from_p76 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p76 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p76 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p76] at hd; omega
  apply via_flag h.invariant p76 hno cases_p76 4734126424671626093963248421186246711767820796603788545970225360141122426752722363847099014595819061553545637682481251990559681227083375554303316146638216726217889400111094510089280905897175486155191014475502386738589969156604861068752533696524708015608050304936874459110572996758330742279787697733650674248719830766173521581165913211548337085307944996 cert_p76
  intro b hb z hx hn hq
  simp only [cases_p76, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p77 h (fill (space_le pairIndex (by decide : refines p76 p77 = true)) hLE (by rw [dim_p77, dim_p76]) hq hx hn)
  · exact from_p48 h (fill (space_le pairIndex (by decide : refines p76 p48 = true)) hLE (by rw [dim_p48, dim_p76]) hq hx hn)
  · exact from_p65 h (fill (space_le pairIndex (by decide : refines p76 p65 = true)) hLE (by rw [dim_p65, dim_p76]) hq hx hn)

private def cases_p84 : List Branch := [⟨29,p85⟩, ⟨35,p77⟩]
private theorem cert_p84 : flagCheck 0 p84 cases_p84 41309575311814618095407964375950575500158184760198174224355941251202167351439928712418645071208306982285176039860066219642480234110070126089941210851552429636542839015856248397368956295828938810629853677860261754443204717995384772322451210549657467860455759538722649153914788130723338365248423986311733710517035810647967024900255756244177616610888266958722051549366845476 = true := by decide +kernel

theorem from_p84 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p84 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p84 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p84] at hd; omega
  apply via_flag h.invariant p84 hno cases_p84 41309575311814618095407964375950575500158184760198174224355941251202167351439928712418645071208306982285176039860066219642480234110070126089941210851552429636542839015856248397368956295828938810629853677860261754443204717995384772322451210549657467860455759538722649153914788130723338365248423986311733710517035810647967024900255756244177616610888266958722051549366845476 cert_p84
  intro b hb z hx hn hq
  simp only [cases_p84, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p85 h (fill (space_le pairIndex (by decide : refines p84 p85 = true)) hLE (by rw [dim_p85, dim_p84]) hq hx hn)
  · exact from_p77 h (fill (space_le pairIndex (by decide : refines p84 p77 = true)) hLE (by rw [dim_p77, dim_p84]) hq hx hn)

end First

end OctonionRank.BorderApolarity.Certificate
