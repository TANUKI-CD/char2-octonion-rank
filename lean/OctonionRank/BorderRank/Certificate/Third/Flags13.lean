import OctonionRank.BorderRank.Certificate.Third.Flags14

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p15 : List Branch := [⟨32,p18⟩, ⟨34,p23⟩, ⟨37,p24⟩]
private theorem cert_p15 : flagCheck 2 p15 cases_p15 230547854576619807682771761931816855932237161403262363650925879692240206274266244036487446015423287799338225581542440956987232174399038722924006457916560485558876305133824786516006949322235351841657554386534125807596669552025795189759097982952006248642563839741654395120516529119745790392037217136700182272615273036840638014960843812775954085703971753099223483060030628807657306393996756516869 = true := by decide +kernel

theorem from_p15 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p15 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p15 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p15] at hd; omega
  apply via_flag h.invariant p15 hno cases_p15 230547854576619807682771761931816855932237161403262363650925879692240206274266244036487446015423287799338225581542440956987232174399038722924006457916560485558876305133824786516006949322235351841657554386534125807596669552025795189759097982952006248642563839741654395120516529119745790392037217136700182272615273036840638014960843812775954085703971753099223483060030628807657306393996756516869 cert_p15
  intro b hb z hx hn hq
  simp only [cases_p15, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p15 p18 = true)) hLE (by rw [dim_p18, dim_p15]) hq hx hn)
  · exact from_p23 h (fill (space_le pairIndex (by decide : refines p15 p23 = true)) hLE (by rw [dim_p23, dim_p15]) hq hx hn)
  · exact from_p24 h (fill (space_le pairIndex (by decide : refines p15 p24 = true)) hLE (by rw [dim_p24, dim_p15]) hq hx hn)

private def cases_p16 : List Branch := [⟨30,p17⟩, ⟨38,p18⟩]
private theorem cert_p16 : flagCheck 2 p16 cases_p16 9093392953626615264911434788279871403765524327829101593319513541940806701200849827923283126887555223426407120836983751525334546365169088804116591918567947193280130991903602054417870072609761054683801933023144417795221780596742208688099439919563500514001383242226296576140332251478375561850252371290460918336349822794390687986371848793941075286999720100067097876615174927292565552245769083377280683606021 = true := by decide +kernel

theorem from_p16 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p16 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p16 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p16] at hd; omega
  apply via_flag h.invariant p16 hno cases_p16 9093392953626615264911434788279871403765524327829101593319513541940806701200849827923283126887555223426407120836983751525334546365169088804116591918567947193280130991903602054417870072609761054683801933023144417795221780596742208688099439919563500514001383242226296576140332251478375561850252371290460918336349822794390687986371848793941075286999720100067097876615174927292565552245769083377280683606021 cert_p16
  intro b hb z hx hn hq
  simp only [cases_p16, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p17 h (fill (space_le pairIndex (by decide : refines p16 p17 = true)) hLE (by rw [dim_p17, dim_p16]) hq hx hn)
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p16 p18 = true)) hLE (by rw [dim_p18, dim_p16]) hq hx hn)

private def cases_p27 : List Branch := [⟨31,p18⟩, ⟨34,p28⟩, ⟨37,p29⟩]
private theorem cert_p27 : flagCheck 2 p27 cases_p27 230547854576619807682771761931816855932237161403262363650925672551714526242924229240394621227239550766526568490498604307737598682902393701042076575687291570259843751815314740343408954981670817508975494264421898098008660794132429242306538294273807737261419645474956370217074708943600265410199778468588191175639466206504720131926321115794892031683094719844123066009238999964135837338067407994885 = true := by decide +kernel

theorem from_p27 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p27 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p27 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p27] at hd; omega
  apply via_flag h.invariant p27 hno cases_p27 230547854576619807682771761931816855932237161403262363650925672551714526242924229240394621227239550766526568490498604307737598682902393701042076575687291570259843751815314740343408954981670817508975494264421898098008660794132429242306538294273807737261419645474956370217074708943600265410199778468588191175639466206504720131926321115794892031683094719844123066009238999964135837338067407994885 cert_p27
  intro b hb z hx hn hq
  simp only [cases_p27, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p27 p18 = true)) hLE (by rw [dim_p18, dim_p27]) hq hx hn)
  · exact from_p28 h (fill (space_le pairIndex (by decide : refines p27 p28 = true)) hLE (by rw [dim_p28, dim_p27]) hq hx hn)
  · exact from_p29 h (fill (space_le pairIndex (by decide : refines p27 p29 = true)) hLE (by rw [dim_p29, dim_p27]) hq hx hn)

private def cases_p32_p25 : List Branch := [⟨29,p36⟩, ⟨30,p35⟩, ⟨32,p28⟩, ⟨37,p34⟩]
private theorem cert_p32_p25 : flagCheck 2 p25 cases_p32_p25 230547854576619807682771761931816855932237161403262318985528108440553842486065455728614772909699756041321204384353637808614415119904872084369337024454211144203264782251933589572891241273405032935368874528642453824440884160139942398276956597561808263426908081673534950268551116331344228206712445943663270739415040825444131821188192508024834174242654935931494692557746923231307208798897008803845 = true := by decide +kernel

private theorem after_p32_p25 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p32 ≤ E) (hno : ¬ E ≤ pairPlane K p25) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 2 31) z₀ ∈ E) (hn₀ : param (blocks 2 31) z₀ ∉ pairPlane K p32)
    (ht₀ : param (blocks 2 31) z₀ ∈ pairPlane K p25) : Fits E := by
  apply via_flag h.invariant p25 hno cases_p32_p25 230547854576619807682771761931816855932237161403262318985528108440553842486065455728614772909699756041321204384353637808614415119904872084369337024454211144203264782251933589572891241273405032935368874528642453824440884160139942398276956597561808263426908081673534950268551116331344228206712445943663270739415040825444131821188192508024834174242654935931494692557746923231307208798897008803845 cert_p32_p25
  intro b hb z hx hn hq
  simp only [cases_p32_p25, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 2 29) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p25 = true)) hy)
    have hL : pairPlane K p36 ≤ E := fill (space_le pairIndex (by decide : refines p32 p36 = true)) hLE (by rw [dim_p36, dim_p32]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p36 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p36 = true)) (space_le pairIndex (by decide : refines p32 p25 = true)) (by rw [dim_p36, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p37 := fill hL (space_le pairIndex (by decide : refines p36 p37 = true)) (by rw [h.dim, dim_p36])
      hx₀ ((space_le pairIndex (by decide : refines p25 p37 = true)) ht₀) hnot
    exact line_p36_p37_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 30) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p25 = true)) hy)
    have hL : pairPlane K p35 ≤ E := fill (space_le pairIndex (by decide : refines p32 p35 = true)) hLE (by rw [dim_p35, dim_p32]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p35 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p35 = true)) (space_le pairIndex (by decide : refines p32 p25 = true)) (by rw [dim_p35, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p40 := fill hL (space_le pairIndex (by decide : refines p35 p40 = true)) (by rw [h.dim, dim_p35])
      hx₀ ((space_le pairIndex (by decide : refines p25 p40 = true)) ht₀) hnot
    exact line_p35_p40_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 32) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p25 = true)) hy)
    have hL : pairPlane K p28 ≤ E := fill (space_le pairIndex (by decide : refines p32 p28 = true)) hLE (by rw [dim_p28, dim_p32]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p28 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p28 = true)) (space_le pairIndex (by decide : refines p32 p25 = true)) (by rw [dim_p28, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p30 := fill hL (space_le pairIndex (by decide : refines p28 p30 = true)) (by rw [h.dim, dim_p28])
      hx₀ ((space_le pairIndex (by decide : refines p25 p30 = true)) ht₀) hnot
    exact line_p28_p30_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 37) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p25 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p34 = true)) (space_le pairIndex (by decide : refines p32 p25 = true)) (by rw [dim_p34, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p43 := fill hL (space_le pairIndex (by decide : refines p34 p43 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p25 p43 = true)) ht₀) hnot
    exact line_p34_p43_31 h hL hU z₀ hx₀ hnot

private def cases_p32 : List Branch := [⟨31,p25⟩, ⟨32,p28⟩, ⟨37,p34⟩]
private theorem cert_p32 : flagCheck 2 p32 cases_p32 230547854576619807682771761931816855932237161403262318985528756437825247330569339116183702567450086502604861492019049167389382002376357063723630230405931944398722546186418192993850137181157388655410303512065006417107781000032243190154149829083558244795802972751570103214948442708746705711056455327064384993632901798441660194484440375933732691838301768444505926861571661149025480886918043402245 = true := by decide +kernel

theorem from_p32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p32 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p32 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p32] at hd; omega
  apply via_flag h.invariant p32 hno cases_p32 230547854576619807682771761931816855932237161403262318985528756437825247330569339116183702567450086502604861492019049167389382002376357063723630230405931944398722546186418192993850137181157388655410303512065006417107781000032243190154149829083558244795802972751570103214948442708746705711056455327064384993632901798441660194484440375933732691838301768444505926861571661149025480886918043402245 cert_p32
  intro b hb z hx hn hq
  simp only [cases_p32, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · by_cases hsub : E ≤ pairPlane K p25
    · exact rational_p25 h hsub
    · exact after_p32_p25 h hLE hsub z hx hn hq
  · exact from_p28 h (fill (space_le pairIndex (by decide : refines p32 p28 = true)) hLE (by rw [dim_p28, dim_p32]) hq hx hn)
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hn)

private def cases_p33_p1 : List Branch := [⟨32,p29⟩, ⟨34,p34⟩, ⟨36,p48⟩]
private theorem cert_p33_p1 : flagCheck 2 p1 cases_p33_p1 87237960207986870760948811563316082379487346352070821708837105436538707331913054017745261115987714304065795082756471623390844026129120974145291625989880453557818399397811720392963569068698268229485028306896938091934542126477161300413826451690740325554046366945576144587216225232703310962960308158874800126480451640213771014475729499848709 = true := by decide +kernel

private theorem after_p33_p1 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p33 ≤ E) (hno : ¬ E ≤ pairPlane K p1) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 2 31) z₀ ∈ E) (hn₀ : param (blocks 2 31) z₀ ∉ pairPlane K p33)
    (ht₀ : param (blocks 2 31) z₀ ∈ pairPlane K p1) : Fits E := by
  apply via_flag h.invariant p1 hno cases_p33_p1 87237960207986870760948811563316082379487346352070821708837105436538707331913054017745261115987714304065795082756471623390844026129120974145291625989880453557818399397811720392963569068698268229485028306896938091934542126477161300413826451690740325554046366945576144587216225232703310962960308158874800126480451640213771014475729499848709 cert_p33_p1
  intro b hb z hx hn hq
  simp only [cases_p33_p1, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 2 32) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p1 = true)) hy)
    have hL : pairPlane K p29 ≤ E := fill (space_le pairIndex (by decide : refines p33 p29 = true)) hLE (by rw [dim_p29, dim_p33]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p29 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p29 = true)) (space_le pairIndex (by decide : refines p33 p1 = true)) (by rw [dim_p29, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p31 := fill hL (space_le pairIndex (by decide : refines p29 p31 = true)) (by rw [h.dim, dim_p29])
      hx₀ ((space_le pairIndex (by decide : refines p1 p31 = true)) ht₀) hnot
    exact line_p29_p31_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 34) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p1 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p33 p34 = true)) hLE (by rw [dim_p34, dim_p33]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p34 = true)) (space_le pairIndex (by decide : refines p33 p1 = true)) (by rw [dim_p34, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p49 := fill hL (space_le pairIndex (by decide : refines p34 p49 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p1 p49 = true)) ht₀) hnot
    exact line_p34_p49_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 36) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p1 = true)) hy)
    have hL : pairPlane K p48 ≤ E := fill (space_le pairIndex (by decide : refines p33 p48 = true)) hLE (by rw [dim_p48, dim_p33]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p48 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p48 = true)) (space_le pairIndex (by decide : refines p33 p1 = true)) (by rw [dim_p48, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p50 := fill hL (space_le pairIndex (by decide : refines p48 p50 = true)) (by rw [h.dim, dim_p48])
      hx₀ ((space_le pairIndex (by decide : refines p1 p50 = true)) ht₀) hnot
    exact line_p48_p50_31 h hL hU z₀ hx₀ hnot

private def cases_p33 : List Branch := [⟨31,p1⟩, ⟨32,p29⟩, ⟨34,p34⟩, ⟨36,p48⟩]
private theorem cert_p33 : flagCheck 2 p33 cases_p33 87237753021034971474987796859487677970869548882716242766814051504376397955876779417569370190180282414020495760759712659381276808489323927553743329066527114736517173525284916495427882315895859222926802383836370427873998474474496705640693026945178031371248954253930539242366267199476936334262026826359137687384776101855209268915959928717317 = true := by decide +kernel

theorem from_p33 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p33 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p33 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p33] at hd; omega
  apply via_flag h.invariant p33 hno cases_p33 87237753021034971474987796859487677970869548882716242766814051504376397955876779417569370190180282414020495760759712659381276808489323927553743329066527114736517173525284916495427882315895859222926802383836370427873998474474496705640693026945178031371248954253930539242366267199476936334262026826359137687384776101855209268915959928717317 cert_p33
  intro b hb z hx hn hq
  simp only [cases_p33, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · by_cases hsub : E ≤ pairPlane K p1
    · exact rational_p1 h hsub
    · exact after_p33_p1 h hLE hsub z hx hn hq
  · exact from_p29 h (fill (space_le pairIndex (by decide : refines p33 p29 = true)) hLE (by rw [dim_p29, dim_p33]) hq hx hn)
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p33 p34 = true)) hLE (by rw [dim_p34, dim_p33]) hq hx hn)
  · exact from_p48 h (fill (space_le pairIndex (by decide : refines p33 p48 = true)) hLE (by rw [dim_p48, dim_p33]) hq hx hn)

private def cases_p54 : List Branch := [⟨30,p56⟩, ⟨33,p58⟩, ⟨37,p57⟩]
private theorem cert_p54 : flagCheck 2 p54 cases_p54 230547854576619807682771761931816855932237172842487674546038527312021853320007952002626135167695878197827884495172143546805661070932385698043362789415406382911014898824372923926695965997570636082251745477632497269836571406264077351628616516980390275767033113338690031799553474689447049906705509132822711039202739620486218943379813975364775616121076037398502170189444750802387211577447162052613 = true := by decide +kernel

theorem from_p54 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p54 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p54 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p54] at hd; omega
  apply via_flag h.invariant p54 hno cases_p54 230547854576619807682771761931816855932237172842487674546038527312021853320007952002626135167695878197827884495172143546805661070932385698043362789415406382911014898824372923926695965997570636082251745477632497269836571406264077351628616516980390275767033113338690031799553474689447049906705509132822711039202739620486218943379813975364775616121076037398502170189444750802387211577447162052613 cert_p54
  intro b hb z hx hn hq
  simp only [cases_p54, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p56 h (fill (space_le pairIndex (by decide : refines p54 p56 = true)) hLE (by rw [dim_p56, dim_p54]) hq hx hn)
  · exact from_p58 h (fill (space_le pairIndex (by decide : refines p54 p58 = true)) hLE (by rw [dim_p58, dim_p54]) hq hx hn)
  · exact from_p57 h (fill (space_le pairIndex (by decide : refines p54 p57 = true)) hLE (by rw [dim_p57, dim_p54]) hq hx hn)

private def cases_p55_p62 : List Branch := [⟨19,p67⟩, ⟨30,p66⟩, ⟨33,p34⟩, ⟨36,p65⟩]
private theorem cert_p55_p62 : flagCheck 2 p62 cases_p55_p62 11439225241385835798060914095961098895766067441002956942050488631380717810231427114671085958268598150381315072012361784155324448192572828668623753231752772615887141879366829513642190201521753473693611838069673085454858577653629782797552081260233306052338162448689371552634596465008867942279692510524137405785696204661795685741262137188864585589850117 = true := by decide +kernel

private theorem after_p55_p62 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p55 ≤ E) (hno : ¬ E ≤ pairPlane K p62) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 2 31) z₀ ∈ E) (hn₀ : param (blocks 2 31) z₀ ∉ pairPlane K p55)
    (ht₀ : param (blocks 2 31) z₀ ∈ pairPlane K p62) : Fits E := by
  apply via_flag h.invariant p62 hno cases_p55_p62 11439225241385835798060914095961098895766067441002956942050488631380717810231427114671085958268598150381315072012361784155324448192572828668623753231752772615887141879366829513642190201521753473693611838069673085454858577653629782797552081260233306052338162448689371552634596465008867942279692510524137405785696204661795685741262137188864585589850117 cert_p55_p62
  intro b hb z hx hn hq
  simp only [cases_p55_p62, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 2 19) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p67 ≤ E := fill (space_le pairIndex (by decide : refines p55 p67 = true)) hLE (by rw [dim_p67, dim_p55]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p67 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p67 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p67, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p68 := fill hL (space_le pairIndex (by decide : refines p67 p68 = true)) (by rw [h.dim, dim_p67])
      hx₀ ((space_le pairIndex (by decide : refines p62 p68 = true)) ht₀) hnot
    exact line_p67_p68_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 30) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p66 ≤ E := fill (space_le pairIndex (by decide : refines p55 p66 = true)) hLE (by rw [dim_p66, dim_p55]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p66 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p66 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p66, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p71 := fill hL (space_le pairIndex (by decide : refines p66 p71 = true)) (by rw [h.dim, dim_p66])
      hx₀ ((space_le pairIndex (by decide : refines p62 p71 = true)) ht₀) hnot
    exact line_p66_p71_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 33) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p55 p34 = true)) hLE (by rw [dim_p34, dim_p55]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p34 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p34, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p47 := fill hL (space_le pairIndex (by decide : refines p34 p47 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p62 p47 = true)) ht₀) hnot
    exact line_p34_p47_31 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 2 36) z ∈ pairPlane K p55) => hn ((space_le pairIndex (by decide : refines p55 p62 = true)) hy)
    have hL : pairPlane K p65 ≤ E := fill (space_le pairIndex (by decide : refines p55 p65 = true)) hLE (by rw [dim_p65, dim_p55]) hq hx hnotL
    have hnot : param (blocks 2 31) z₀ ∉ pairPlane K p65 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p55 p65 = true)) (space_le pairIndex (by decide : refines p55 p62 = true)) (by rw [dim_p65, dim_p55]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p73 := fill hL (space_le pairIndex (by decide : refines p65 p73 = true)) (by rw [h.dim, dim_p65])
      hx₀ ((space_le pairIndex (by decide : refines p62 p73 = true)) ht₀) hnot
    exact line_p65_p73_31 h hL hU z₀ hx₀ hnot

private def cases_p55 : List Branch := [⟨31,p62⟩, ⟨33,p34⟩, ⟨36,p65⟩]
private theorem cert_p55 : flagCheck 2 p55 cases_p55 11439225241385836446462756840024366680077582796626213587620526175262339982771881455426272357685015484623411231748880214944582116404035599397132690584576060806625081143886621728030919005213192661294585578063990174564008232387568855658851885099156202922481704159231389867156437328987348881292266649124893038802189345468394497313427901778773996122144773 = true := by decide +kernel

theorem from_p55 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p55 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p55 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p55] at hd; omega
  apply via_flag h.invariant p55 hno cases_p55 11439225241385836446462756840024366680077582796626213587620526175262339982771881455426272357685015484623411231748880214944582116404035599397132690584576060806625081143886621728030919005213192661294585578063990174564008232387568855658851885099156202922481704159231389867156437328987348881292266649124893038802189345468394497313427901778773996122144773 cert_p55
  intro b hb z hx hn hq
  simp only [cases_p55, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · by_cases hsub : E ≤ pairPlane K p62
    · exact rational_p62 h hsub
    · exact after_p55_p62 h hLE hsub z hx hn hq
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p55 p34 = true)) hLE (by rw [dim_p34, dim_p55]) hq hx hn)
  · exact from_p65 h (fill (space_le pairIndex (by decide : refines p55 p65 = true)) hLE (by rw [dim_p65, dim_p55]) hq hx hn)

private def cases_p75 : List Branch := [⟨33,p79⟩, ⟨34,p77⟩, ⟨36,p78⟩]
private theorem cert_p75 : flagCheck 2 p75 cases_p75 11439225355647748172343500540782313193965181045814806047422772661507150856602836233139631034794929927417756246994867327494962579104578770218792961751499099450257137558961560254908802765357148458451080017527388190388618452640820754890850849194121186854054024560469510037914634400592268640651506739696314035770779629541005391347653142846404924910075909 = true := by decide +kernel

theorem from_p75 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p75 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p75 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p75] at hd; omega
  apply via_flag h.invariant p75 hno cases_p75 11439225355647748172343500540782313193965181045814806047422772661507150856602836233139631034794929927417756246994867327494962579104578770218792961751499099450257137558961560254908802765357148458451080017527388190388618452640820754890850849194121186854054024560469510037914634400592268640651506739696314035770779629541005391347653142846404924910075909 cert_p75
  intro b hb z hx hn hq
  simp only [cases_p75, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p79 h (fill (space_le pairIndex (by decide : refines p75 p79 = true)) hLE (by rw [dim_p79, dim_p75]) hq hx hn)
  · exact from_p77 h (fill (space_le pairIndex (by decide : refines p75 p77 = true)) hLE (by rw [dim_p77, dim_p75]) hq hx hn)
  · exact from_p78 h (fill (space_le pairIndex (by decide : refines p75 p78 = true)) hLE (by rw [dim_p78, dim_p75]) hq hx hn)

private def cases_p76 : List Branch := [⟨31,p78⟩, ⟨33,p48⟩, ⟨34,p65⟩]
private theorem cert_p76 : flagCheck 2 p76 cases_p76 11439225355647748172344977267622442012724167244893031583880262411069150682755688115462159398542872561113792131951507587854809246279045389504186178052734803727212966243240621502414314699245448845263806919021347794357738481297663154579891037559446979738343918014771886322571616910825346180022751281025452464966816670023086775032487664376401164284985349 = true := by decide +kernel

theorem from_p76 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p76 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p76 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p76] at hd; omega
  apply via_flag h.invariant p76 hno cases_p76 11439225355647748172344977267622442012724167244893031583880262411069150682755688115462159398542872561113792131951507587854809246279045389504186178052734803727212966243240621502414314699245448845263806919021347794357738481297663154579891037559446979738343918014771886322571616910825346180022751281025452464966816670023086775032487664376401164284985349 cert_p76
  intro b hb z hx hn hq
  simp only [cases_p76, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p78 h (fill (space_le pairIndex (by decide : refines p76 p78 = true)) hLE (by rw [dim_p78, dim_p76]) hq hx hn)
  · exact from_p48 h (fill (space_le pairIndex (by decide : refines p76 p48 = true)) hLE (by rw [dim_p48, dim_p76]) hq hx hn)
  · exact from_p65 h (fill (space_le pairIndex (by decide : refines p76 p65 = true)) hLE (by rw [dim_p65, dim_p76]) hq hx hn)

private def cases_p84 : List Branch := [⟨30,p85⟩, ⟨35,p78⟩]
private theorem cert_p84 : flagCheck 2 p84 cases_p84 72219537258349434461369778407852671884549802234617658336410476879299693919321312892362299185719674464198175412832882056548228676041823514129452838081607214406694949537701110909814741669868253715743713809127041889000273278664393536469721085470821315016018287951824048677480247722734983143488064361998173092042847451697958574915153795420190974788131267122189886019002695685 = true := by decide +kernel

theorem from_p84 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p84 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p84 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p84] at hd; omega
  apply via_flag h.invariant p84 hno cases_p84 72219537258349434461369778407852671884549802234617658336410476879299693919321312892362299185719674464198175412832882056548228676041823514129452838081607214406694949537701110909814741669868253715743713809127041889000273278664393536469721085470821315016018287951824048677480247722734983143488064361998173092042847451697958574915153795420190974788131267122189886019002695685 cert_p84
  intro b hb z hx hn hq
  simp only [cases_p84, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p85 h (fill (space_le pairIndex (by decide : refines p84 p85 = true)) hLE (by rw [dim_p85, dim_p84]) hq hx hn)
  · exact from_p78 h (fill (space_le pairIndex (by decide : refines p84 p78 = true)) hLE (by rw [dim_p78, dim_p84]) hq hx hn)

end Third

end OctonionRank.BorderApolarity.Certificate
