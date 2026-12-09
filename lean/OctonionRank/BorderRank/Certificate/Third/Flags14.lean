import OctonionRank.BorderRank.Certificate.Third.Lines

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p17 : List Branch := [⟨26,p19⟩, ⟨38,p20⟩]
private theorem cert_p17 : flagCheck 2 p17 cases_p17 9093392953626615264911434788279871403765524327829101593319513541940806701200849827923283126887555223426407120836964565438374602616979643082540462641580909621654240820835080863580232079874814653294572753362189210097371961542911622872613254678891381922597182829736681039720630048506586255572694254156214875216155248594728476802964280273025454126950281946699143350564920316523954005824951733340734102700037 = true := by decide +kernel

theorem from_p17 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p17 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p17 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p17] at hd; omega
  apply via_flag h.invariant p17 hno cases_p17 9093392953626615264911434788279871403765524327829101593319513541940806701200849827923283126887555223426407120836964565438374602616979643082540462641580909621654240820835080863580232079874814653294572753362189210097371961542911622872613254678891381922597182829736681039720630048506586255572694254156214875216155248594728476802964280273025454126950281946699143350564920316523954005824951733340734102700037 cert_p17
  intro b hb z hx hn hq
  simp only [cases_p17, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p19 := fill hLE (space_le pairIndex (by decide : refines p17 p19 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p19 h hU
  · have hU : E ≤ pairPlane K p20 := fill hLE (space_le pairIndex (by decide : refines p17 p20 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p20 h hU

private def cases_p18 : List Branch := [⟨30,p20⟩, ⟨34,p21⟩, ⟨37,p22⟩]
private theorem cert_p18 : flagCheck 2 p18 cases_p18 230547854576619807682771761931816855932237161403262363650925023964166905161181199305087579677352767598214658582476099389595303652150603550559312518215318409241561494703258694130848021882526128041069371586988529367987190748925332587168195662510923873756525529000541243060396222818292146204774355753680153478551284163977501842424782835083697731388217451783070940489547178503273532589173874098181 = true := by decide +kernel

theorem from_p18 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p18 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p18 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p18] at hd; omega
  apply via_flag h.invariant p18 hno cases_p18 230547854576619807682771761931816855932237161403262363650925023964166905161181199305087579677352767598214658582476099389595303652150603550559312518215318409241561494703258694130848021882526128041069371586988529367987190748925332587168195662510923873756525529000541243060396222818292146204774355753680153478551284163977501842424782835083697731388217451783070940489547178503273532589173874098181 cert_p18
  intro b hb z hx hn hq
  simp only [cases_p18, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p20 := fill hLE (space_le pairIndex (by decide : refines p18 p20 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p20 h hU
  · have hU : E ≤ pairPlane K p21 := fill hLE (space_le pairIndex (by decide : refines p18 p21 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p21 h hU
  · have hU : E ≤ pairPlane K p22 := fill hLE (space_le pairIndex (by decide : refines p18 p22 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p22 h hU

private def cases_p23 : List Branch := [⟨31,p25⟩, ⟨32,p21⟩, ⟨37,p26⟩]
private theorem cert_p23 : flagCheck 2 p23 cases_p23 230547854576619807682771761931816855932237161403262318985528963578350927361911353912276527355633823535416518583062885816639015493873002085605560112635200859697755099504928239166448131521721922988092363634177234126695789757925609137606709517761756756176947167018268128118390262884892230692893893995176376090608708628777578077518963072914794745859178801699606343912363289992546949942847391924229 = true := by decide +kernel

theorem from_p23 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p23 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p23 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p23] at hd; omega
  apply via_flag h.invariant p23 hno cases_p23 230547854576619807682771761931816855932237161403262318985528963578350927361911353912276527355633823535416518583062885816639015493873002085605560112635200859697755099504928239166448131521721922988092363634177234126695789757925609137606709517761756756176947167018268128118390262884892230692893893995176376090608708628777578077518963072914794745859178801699606343912363289992546949942847391924229 cert_p23
  intro b hb z hx hn hq
  simp only [cases_p23, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p25 := fill hLE (space_le pairIndex (by decide : refines p23 p25 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p25 h hU
  · have hU : E ≤ pairPlane K p21 := fill hLE (space_le pairIndex (by decide : refines p23 p21 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p21 h hU
  · have hU : E ≤ pairPlane K p26 := fill hLE (space_le pairIndex (by decide : refines p23 p26 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p26 h hU

private def cases_p24 : List Branch := [⟨31,p1⟩, ⟨32,p22⟩, ⟨34,p26⟩, ⟨36,p2⟩]
private theorem cert_p24 : flagCheck 2 p24 cases_p24 87237960161560651506329811655580502759053285915527899857857888153626031447373424439451300072409551329319528314078222705553874802829888461886425389188639342446105182283178282442880442004574057734307946578103068452777440294650642230622530465613290022468224761084266457125400789896457998388282903859614238104435567730698730737971889277239301 = true := by decide +kernel

theorem from_p24 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p24 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p24 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p24] at hd; omega
  apply via_flag h.invariant p24 hno cases_p24 87237960161560651506329811655580502759053285915527899857857888153626031447373424439451300072409551329319528314078222705553874802829888461886425389188639342446105182283178282442880442004574057734307946578103068452777440294650642230622530465613290022468224761084266457125400789896457998388282903859614238104435567730698730737971889277239301 cert_p24
  intro b hb z hx hn hq
  simp only [cases_p24, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p24 p1 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p22 := fill hLE (space_le pairIndex (by decide : refines p24 p22 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p22 h hU
  · have hU : E ≤ pairPlane K p26 := fill hLE (space_le pairIndex (by decide : refines p24 p26 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p26 h hU
  · have hU : E ≤ pairPlane K p2 := fill hLE (space_le pairIndex (by decide : refines p24 p2 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p2 h hU

private def cases_p28 : List Branch := [⟨31,p30⟩, ⟨37,p5⟩]
private theorem cert_p28 : flagCheck 2 p28 cases_p28 230547854576619807682771761931816855932237161403262318985528756437825247330569339116183702567450086502604861492019049167389382002376357063723630230405931944398722546186418192993850137181157388655410303512065006417107781000032243190154149829083558244795802972751570103214948442708746705711056455327064384993632901798441660194484440375933732691838301768444505926861571661149025480886918043402245 = true := by decide +kernel

theorem from_p28 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p28 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p28 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p28] at hd; omega
  apply via_flag h.invariant p28 hno cases_p28 230547854576619807682771761931816855932237161403262318985528756437825247330569339116183702567450086502604861492019049167389382002376357063723630230405931944398722546186418192993850137181157388655410303512065006417107781000032243190154149829083558244795802972751570103214948442708746705711056455327064384993632901798441660194484440375933732691838301768444505926861571661149025480886918043402245 cert_p28
  intro b hb z hx hn hq
  simp only [cases_p28, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p30 := fill hLE (space_le pairIndex (by decide : refines p28 p30 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact line_p28_p30_31 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p28 p5 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p5 h hU

private def cases_p29 : List Branch := [⟨31,p31⟩, ⟨34,p5⟩, ⟨36,p6⟩]
private theorem cert_p29 : flagCheck 2 p29 cases_p29 87237753021034971474987796859487677970869548882716242766814051504376397955876779417569370190180282414020495760759712659381276808489323927553743329066527114736517173525284916495427882315895859222926802383836370427873998474474496705640693026945178031371248954253930539242366267199476936334262026826359137687384776101855209268915959928717317 = true := by decide +kernel

theorem from_p29 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p29 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p29 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p29] at hd; omega
  apply via_flag h.invariant p29 hno cases_p29 87237753021034971474987796859487677970869548882716242766814051504376397955876779417569370190180282414020495760759712659381276808489323927553743329066527114736517173525284916495427882315895859222926802383836370427873998474474496705640693026945178031371248954253930539242366267199476936334262026826359137687384776101855209268915959928717317 cert_p29
  intro b hb z hx hn hq
  simp only [cases_p29, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p31 := fill hLE (space_le pairIndex (by decide : refines p29 p31 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact line_p29_p31_31 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p29 p5 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p5 h hU
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p29 p6 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p6 h hU

private def cases_p34 : List Branch := [⟨31,p45⟩, ⟨32,p5⟩, ⟨36,p4⟩]
private theorem cert_p34 : flagCheck 2 p34 cases_p34 649669250031477112103714713828520362147625164614361435842363727532546806396817124122993510545528337237355491502968665384608302741689088671649266385415236451549528418150978495020644585596584212957655316320801493321692722544868925244952108411980830344455518447765397440199804368029467463523890365731537250164926554601282387961163284485 = true := by decide +kernel

theorem from_p34 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p34 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p34 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p34] at hd; omega
  apply via_flag h.invariant p34 hno cases_p34 649669250031477112103714713828520362147625164614361435842363727532546806396817124122993510545528337237355491502968665384608302741689088671649266385415236451549528418150978495020644585596584212957655316320801493321692722544868925244952108411980830344455518447765397440199804368029467463523890365731537250164926554601282387961163284485 cert_p34
  intro b hb z hx hn hq
  simp only [cases_p34, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p45 := fill hLE (space_le pairIndex (by decide : refines p34 p45 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact line_p34_p45_31 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p34 p5 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p5 h hU
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p34 p4 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p4 h hU

private def cases_p48 : List Branch := [⟨31,p50⟩, ⟨32,p6⟩, ⟨34,p4⟩]
private theorem cert_p48 : flagCheck 2 p48 cases_p48 87237753068937917569735615526209456669529145776748914179793094940140956162944772743805964929794330345407022889284628751684865317181772741048313842823596910127291638145430288333811396192746971212063488081750268723873499995341204140757781897312521788759446844772222736937259241906966790238077860321656740191511043696204771075416039526236165 = true := by decide +kernel

theorem from_p48 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p48 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p48 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p48] at hd; omega
  apply via_flag h.invariant p48 hno cases_p48 87237753068937917569735615526209456669529145776748914179793094940140956162944772743805964929794330345407022889284628751684865317181772741048313842823596910127291638145430288333811396192746971212063488081750268723873499995341204140757781897312521788759446844772222736937259241906966790238077860321656740191511043696204771075416039526236165 cert_p48
  intro b hb z hx hn hq
  simp only [cases_p48, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p50 := fill hLE (space_le pairIndex (by decide : refines p48 p50 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact line_p48_p50_31 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p48 p6 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact rational_p6 h hU
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p48 p4 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact rational_p4 h hU

private def cases_p56 : List Branch := [⟨33,p41⟩, ⟨37,p59⟩]
private theorem cert_p56 : flagCheck 2 p56 cases_p56 230547854576619807682771761931816855932237172842487674546038527312021853320007952002626135167695878197834740246059113236076261382950760286343060639666966082949859077365815492366518763167324697904559228419622194259648285635937485110647434476301415418008219886624689238069444705731610274790736071218668331942819216808845467922013741952119806694056829849474647432692023168104295227908385830600709 = true := by decide +kernel

theorem from_p56 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p56 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p56 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p56] at hd; omega
  apply via_flag h.invariant p56 hno cases_p56 230547854576619807682771761931816855932237172842487674546038527312021853320007952002626135167695878197834740246059113236076261382950760286343060639666966082949859077365815492366518763167324697904559228419622194259648285635937485110647434476301415418008219886624689238069444705731610274790736071218668331942819216808845467922013741952119806694056829849474647432692023168104295227908385830600709 cert_p56
  intro b hb z hx hn hq
  simp only [cases_p56, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p41 := fill hLE (space_le pairIndex (by decide : refines p56 p41 = true))
      (by rw [h.dim, dim_p56]) hx hq hn
    exact rational_p41 h hU
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p56 p59 = true))
      (by rw [h.dim, dim_p56]) hx hq hn
    exact rational_p59 h hU

private def cases_p57 : List Branch := [⟨19,p63⟩, ⟨30,p59⟩, ⟨31,p62⟩, ⟨33,p44⟩, ⟨36,p64⟩]
private theorem cert_p57 : flagCheck 2 p57 cases_p57 11439225241385835798060914095961098895766067441002956941212235701376135489335750575195613760520268620998422904581291942331695453607607921038941407724845778158363314204805981511173766246396444136183159682790043888920456195014173798660186238253600851435623752615980923475435656073858102378946373297775958859632705423773978148251471569192120101420138501 = true := by decide +kernel

theorem from_p57 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p57 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p57 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p57] at hd; omega
  apply via_flag h.invariant p57 hno cases_p57 11439225241385835798060914095961098895766067441002956941212235701376135489335750575195613760520268620998422904581291942331695453607607921038941407724845778158363314204805981511173766246396444136183159682790043888920456195014173798660186238253600851435623752615980923475435656073858102378946373297775958859632705423773978148251471569192120101420138501 cert_p57
  intro b hb z hx hn hq
  simp only [cases_p57, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p63 := fill hLE (space_le pairIndex (by decide : refines p57 p63 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p63 h hU
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p57 p59 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p59 h hU
  · have hU : E ≤ pairPlane K p62 := fill hLE (space_le pairIndex (by decide : refines p57 p62 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p62 h hU
  · have hU : E ≤ pairPlane K p44 := fill hLE (space_le pairIndex (by decide : refines p57 p44 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p44 h hU
  · have hU : E ≤ pairPlane K p64 := fill hLE (space_le pairIndex (by decide : refines p57 p64 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p64 h hU

private def cases_p58 : List Branch := [⟨29,p60⟩, ⟨30,p41⟩, ⟨31,p25⟩, ⟨32,p61⟩, ⟨37,p44⟩]
private theorem cert_p58 : flagCheck 2 p58 cases_p58 230547854576619807682771761931816855932237161403262318985528108035982503267254240855966154111285334679928994116597692815158849429491792699560973880152982103353071359296233374638960385815708617829250354879966453379695595080534681917910838316919858656959366784419107805688661581526312693978232294696264614506803759952728631981572890705882293037418395410475918324555694595831222205929647146795013 = true := by decide +kernel

theorem from_p58 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p58 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p58 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p58] at hd; omega
  apply via_flag h.invariant p58 hno cases_p58 230547854576619807682771761931816855932237161403262318985528108035982503267254240855966154111285334679928994116597692815158849429491792699560973880152982103353071359296233374638960385815708617829250354879966453379695595080534681917910838316919858656959366784419107805688661581526312693978232294696264614506803759952728631981572890705882293037418395410475918324555694595831222205929647146795013 cert_p58
  intro b hb z hx hn hq
  simp only [cases_p58, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p60 := fill hLE (space_le pairIndex (by decide : refines p58 p60 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p60 h hU
  · have hU : E ≤ pairPlane K p41 := fill hLE (space_le pairIndex (by decide : refines p58 p41 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p41 h hU
  · have hU : E ≤ pairPlane K p25 := fill hLE (space_le pairIndex (by decide : refines p58 p25 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p25 h hU
  · have hU : E ≤ pairPlane K p61 := fill hLE (space_le pairIndex (by decide : refines p58 p61 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p61 h hU
  · have hU : E ≤ pairPlane K p44 := fill hLE (space_le pairIndex (by decide : refines p58 p44 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p44 h hU

private def cases_p65 : List Branch := [⟨31,p73⟩, ⟨33,p4⟩]
private theorem cert_p65 : flagCheck 2 p65 cases_p65 11439225241385836446510659786119114498744304575324873184514558846675319026207646013633340351011252079363025279680266742073107032496339187905825139398070631320382150939277396192651064377051576175171436690053126860261922130683568357179718592534273291792849047916619587757674729526682241855999756503028708872297486947972520764907777463585274075719663621 = true := by decide +kernel

theorem from_p65 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p65 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p65 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p65] at hd; omega
  apply via_flag h.invariant p65 hno cases_p65 11439225241385836446510659786119114498744304575324873184514558846675319026207646013633340351011252079363025279680266742073107032496339187905825139398070631320382150939277396192651064377051576175171436690053126860261922130683568357179718592534273291792849047916619587757674729526682241855999756503028708872297486947972520764907777463585274075719663621 cert_p65
  intro b hb z hx hn hq
  simp only [cases_p65, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p73 := fill hLE (space_le pairIndex (by decide : refines p65 p73 = true))
      (by rw [h.dim, dim_p65]) hx hq hn
    exact line_p65_p73_31 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p65 p4 = true))
      (by rw [h.dim, dim_p65]) hx hq hn
    exact rational_p4 h hU

private def cases_p77 : List Branch := [⟨31,p62⟩, ⟨33,p46⟩, ⟨36,p74⟩]
private theorem cert_p77 : flagCheck 2 p77 cases_p77 11439225241385836446509183059278985679985318376246647649174739670452762294582362850611441584261082151510845617965052937478099024768492445460008383772710919653458092487746132281770117716663688238372645995598672851672005278879333936340499528177790771730845034239261808909283000871316851734406270912030475171305437615340862764542663699384270481904369669 = true := by decide +kernel

theorem from_p77 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p77 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p77 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p77] at hd; omega
  apply via_flag h.invariant p77 hno cases_p77 11439225241385836446509183059278985679985318376246647649174739670452762294582362850611441584261082151510845617965052937478099024768492445460008383772710919653458092487746132281770117716663688238372645995598672851672005278879333936340499528177790771730845034239261808909283000871316851734406270912030475171305437615340862764542663699384270481904369669 cert_p77
  intro b hb z hx hn hq
  simp only [cases_p77, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p62 := fill hLE (space_le pairIndex (by decide : refines p77 p62 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p62 h hU
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p77 p46 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p74 := fill hLE (space_le pairIndex (by decide : refines p77 p74 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p74 h hU

private def cases_p78 : List Branch := [⟨30,p80⟩, ⟨33,p51⟩, ⟨34,p74⟩]
private theorem cert_p78 : flagCheck 2 p78 cases_p78 11439225355647747523896798980514035018644061646176905688545649836583801455869947599922143249900307221392686529960935499934565345305964077824096466047733320205914106538875100373239701841768192902834731449688189186913955237127618262461075922346421469188911893341074713814662099357948135224056716903291148838760796141511582213196652741742866243778510853 = true := by decide +kernel

theorem from_p78 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p78 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p78 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p78] at hd; omega
  apply via_flag h.invariant p78 hno cases_p78 11439225355647747523896798980514035018644061646176905688545649836583801455869947599922143249900307221392686529960935499934565345305964077824096466047733320205914106538875100373239701841768192902834731449688189186913955237127618262461075922346421469188911893341074713814662099357948135224056716903291148838760796141511582213196652741742866243778510853 cert_p78
  intro b hb z hx hn hq
  simp only [cases_p78, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p80 := fill hLE (space_le pairIndex (by decide : refines p78 p80 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p80 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p78 p51 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p51 h hU
  · have hU : E ≤ pairPlane K p74 := fill hLE (space_le pairIndex (by decide : refines p78 p74 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p74 h hU

private def cases_p79 : List Branch := [⟨31,p1⟩, ⟨32,p3⟩, ⟨34,p46⟩, ⟨36,p51⟩]
private theorem cert_p79 : flagCheck 2 p79 cases_p79 87237753067461190729606796767223257591303609319259164617793268787289073840416408995863331233758445388766762529437961577218246031788556439812609565867768225848230390639918354445511009380020069718103884112630240067031100306301015775431989013022628334457070560115240226704181702535722248908939431125619699709429660011370249545419800151326725 = true := by decide +kernel

theorem from_p79 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p79 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p79 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p79] at hd; omega
  apply via_flag h.invariant p79 hno cases_p79 87237753067461190729606796767223257591303609319259164617793268787289073840416408995863331233758445388766762529437961577218246031788556439812609565867768225848230390639918354445511009380020069718103884112630240067031100306301015775431989013022628334457070560115240226704181702535722248908939431125619699709429660011370249545419800151326725 cert_p79
  intro b hb z hx hn hq
  simp only [cases_p79, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p79 p1 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p3 := fill hLE (space_le pairIndex (by decide : refines p79 p3 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p3 h hU
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p79 p46 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p79 p51 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p51 h hU

private def cases_p85 : List Branch := [⟨26,p86⟩, ⟨35,p80⟩]
private theorem cert_p85 : flagCheck 2 p85 cases_p85 72219537258349434461369778407852671884549802234617658336410476879299693919321312873179789198479991191979293863603451588123660292464862817123443814158328371087947376766447679064969507090064952447635048110914106003401382191844607312549396800742109423141469364374546501642802320219051904183518814939654753177728504838615652523436710206983849499458534825142161246288156295173 = true := by decide +kernel

theorem from_p85 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hLE : pairPlane K p85 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p85 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p85] at hd; omega
  apply via_flag h.invariant p85 hno cases_p85 72219537258349434461369778407852671884549802234617658336410476879299693919321312873179789198479991191979293863603451588123660292464862817123443814158328371087947376766447679064969507090064952447635048110914106003401382191844607312549396800742109423141469364374546501642802320219051904183518814939654753177728504838615652523436710206983849499458534825142161246288156295173 cert_p85
  intro b hb z hx hn hq
  simp only [cases_p85, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p86 := fill hLE (space_le pairIndex (by decide : refines p85 p86 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p86 h hU
  · have hU : E ≤ pairPlane K p80 := fill hLE (space_le pairIndex (by decide : refines p85 p80 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p80 h hU

end Third

end OctonionRank.BorderApolarity.Certificate
