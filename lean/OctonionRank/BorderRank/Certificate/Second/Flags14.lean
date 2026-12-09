import OctonionRank.BorderRank.Certificate.Second.Lines

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p17 : List Branch := [⟨21,p19⟩, ⟨38,p20⟩]
private theorem cert_p17 : flagCheck 1 p17 cases_p17 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679606866104962289016079439209166944804405583102703689989983183847166836447976571025259472465805264068218603945751525424121380001461483059006964132181565459141623479761248706936940726142708417662707629669330166314347227646475053887695505671360230200810423521595765441953937 = true := by decide +kernel

theorem from_p17 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p17 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p17 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p17] at hd; omega
  apply via_flag h.invariant p17 hno cases_p17 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679606866104962289016079439209166944804405583102703689989983183847166836447976571025259472465805264068218603945751525424121380001461483059006964132181565459141623479761248706936940726142708417662707629669330166314347227646475053887695505671360230200810423521595765441953937 cert_p17
  intro b hb z hx hn hq
  simp only [cases_p17, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p19 := fill hLE (space_le pairIndex (by decide : refines p17 p19 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p19 h hU
  · have hU : E ≤ pairPlane K p20 := fill hLE (space_le pairIndex (by decide : refines p17 p20 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p20 h hU

private def cases_p18 : List Branch := [⟨24,p20⟩, ⟨35,p21⟩, ⟨36,p22⟩]
private theorem cert_p18 : flagCheck 1 p18 cases_p18 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977603909398560551036777846506291887088831427094455022273743003590063707809222509212242513840639667813116869605289705286973651016408299845905788566063204516558533138414497231307990023864051445860212214952147857055170672319770054745318546164493263953330070022510899888128145 = true := by decide +kernel

theorem from_p18 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p18 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p18 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p18] at hd; omega
  apply via_flag h.invariant p18 hno cases_p18 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977603909398560551036777846506291887088831427094455022273743003590063707809222509212242513840639667813116869605289705286973651016408299845905788566063204516558533138414497231307990023864051445860212214952147857055170672319770054745318546164493263953330070022510899888128145 cert_p18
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

private def cases_p23 : List Branch := [⟨26,p5⟩, ⟨33,p25⟩, ⟨36,p6⟩]
private theorem cert_p23 : flagCheck 1 p23 cases_p23 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 = true := by decide +kernel

theorem from_p23 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p23 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p23 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p23] at hd; omega
  apply via_flag h.invariant p23 hno cases_p23 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 cert_p23
  intro b hb z hx hn hq
  simp only [cases_p23, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p23 p5 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p5 h hU
  · have hU : E ≤ pairPlane K p25 := fill hLE (space_le pairIndex (by decide : refines p23 p25 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact line_p23_p25_33 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p23 p6 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p6 h hU

private def cases_p24 : List Branch := [⟨33,p26⟩, ⟨35,p6⟩]
private theorem cert_p24 : flagCheck 1 p24 cases_p24 975265437969993141085434475393183975568209498868781907936015811479987780414880524532705967974385817013742955243874580054660776534838444299986550114971527225243714409960914110410488551943026945265759688164075358172811626336654068721786312356505941928041699799019300265677835423502801838371344034922595945720731360462120556035125383042283408634717586444907446417 = true := by decide +kernel

theorem from_p24 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p24 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p24 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p24] at hd; omega
  apply via_flag h.invariant p24 hno cases_p24 975265437969993141085434475393183975568209498868781907936015811479987780414880524532705967974385817013742955243874580054660776534838444299986550114971527225243714409960914110410488551943026945265759688164075358172811626336654068721786312356505941928041699799019300265677835423502801838371344034922595945720731360462120556035125383042283408634717586444907446417 cert_p24
  intro b hb z hx hn hq
  simp only [cases_p24, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p26 := fill hLE (space_le pairIndex (by decide : refines p24 p26 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact line_p24_p26_33 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p24 p6 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p6 h hU

private def cases_p28 : List Branch := [⟨25,p21⟩, ⟨26,p3⟩, ⟨33,p1⟩, ⟨36,p30⟩]
private theorem cert_p28 : flagCheck 1 p28 cases_p28 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949321548975114588104896747564265003907808298994675628202736402383545386477698334027148102644556903262944686998614420673363810954761564670052395952472277079418933104935784579971172149869843657018290742483806807661508318058450294176051165703092726545170142076723305583214737 = true := by decide +kernel

theorem from_p28 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p28 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p28 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p28] at hd; omega
  apply via_flag h.invariant p28 hno cases_p28 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949321548975114588104896747564265003907808298994675628202736402383545386477698334027148102644556903262944686998614420673363810954761564670052395952472277079418933104935784579971172149869843657018290742483806807661508318058450294176051165703092726545170142076723305583214737 cert_p28
  intro b hb z hx hn hq
  simp only [cases_p28, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p21 := fill hLE (space_le pairIndex (by decide : refines p28 p21 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p21 h hU
  · have hU : E ≤ pairPlane K p3 := fill hLE (space_le pairIndex (by decide : refines p28 p3 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p3 h hU
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p28 p1 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p30 := fill hLE (space_le pairIndex (by decide : refines p28 p30 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p30 h hU

private def cases_p29 : List Branch := [⟨25,p22⟩, ⟨33,p31⟩, ⟨35,p30⟩]
private theorem cert_p29 : flagCheck 1 p29 cases_p29 975265437969993141085434475393184092151907403879698078973335521576356640959510788678566141553308974165610873538865407418635347034281104573479671645138940493295064002013251196711259800120077606580071394498972708128907882978880244841888100847247884182277736696867164040726975304651044126107925978677147324117057106234732219484816517216258893410909989946993410193 = true := by decide +kernel

theorem from_p29 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p29 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p29 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p29] at hd; omega
  apply via_flag h.invariant p29 hno cases_p29 975265437969993141085434475393184092151907403879698078973335521576356640959510788678566141553308974165610873538865407418635347034281104573479671645138940493295064002013251196711259800120077606580071394498972708128907882978880244841888100847247884182277736696867164040726975304651044126107925978677147324117057106234732219484816517216258893410909989946993410193 cert_p29
  intro b hb z hx hn hq
  simp only [cases_p29, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p22 := fill hLE (space_le pairIndex (by decide : refines p29 p22 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p22 h hU
  · have hU : E ≤ pairPlane K p31 := fill hLE (space_le pairIndex (by decide : refines p29 p31 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p31 h hU
  · have hU : E ≤ pairPlane K p30 := fill hLE (space_le pairIndex (by decide : refines p29 p30 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p30 h hU

private def cases_p34 : List Branch := [⟨25,p5⟩, ⟨33,p36⟩, ⟨36,p4⟩]
private theorem cert_p34 : flagCheck 1 p34 cases_p34 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 = true := by decide +kernel

theorem from_p34 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p34 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p34 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p34] at hd; omega
  apply via_flag h.invariant p34 hno cases_p34 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 cert_p34
  intro b hb z hx hn hq
  simp only [cases_p34, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p34 p5 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p5 h hU
  · have hU : E ≤ pairPlane K p36 := fill hLE (space_le pairIndex (by decide : refines p34 p36 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact line_p34_p36_33 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p34 p4 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p4 h hU

private def cases_p35 : List Branch := [⟨25,p6⟩, ⟨26,p4⟩, ⟨33,p40⟩]
private theorem cert_p35 : flagCheck 1 p35 cases_p35 10643984983967251624846655714126418263794742512300348440404728328641531058929871914674974023038875167281220349817891626834531083868813659516967859723440004122743721636937629652354115392512301529710407324153309616818818794726957532706676740275825139470050424605062515366211930787644633790342748741146675545824319746370193620219805045734039244091949201 = true := by decide +kernel

theorem from_p35 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p35 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p35 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p35] at hd; omega
  apply via_flag h.invariant p35 hno cases_p35 10643984983967251624846655714126418263794742512300348440404728328641531058929871914674974023038875167281220349817891626834531083868813659516967859723440004122743721636937629652354115392512301529710407324153309616818818794726957532706676740275825139470050424605062515366211930787644633790342748741146675545824319746370193620219805045734039244091949201 cert_p35
  intro b hb z hx hn hq
  simp only [cases_p35, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p35 p6 = true))
      (by rw [h.dim, dim_p35]) hx hq hn
    exact rational_p6 h hU
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p35 p4 = true))
      (by rw [h.dim, dim_p35]) hx hq hn
    exact rational_p4 h hU
  · have hU : E ≤ pairPlane K p40 := fill hLE (space_le pairIndex (by decide : refines p35 p40 = true))
      (by rw [h.dim, dim_p35]) hx hq hn
    exact line_p35_p40_33 h hLE hU z hx hn

private def cases_p57 : List Branch := [⟨24,p59⟩, ⟨34,p37⟩, ⟨36,p60⟩]
private theorem cert_p57 : flagCheck 1 p57 cases_p57 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627882269734730058341797213009446035334492594529790117574747037203355485028899088904691515203850422028175502551325638304026997318944386606257440805393859175967097107229893448832990882090630002665896023578772707331767407218939702788920386095644037381547173202992695923966097 = true := by decide +kernel

theorem from_p57 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p57 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p57 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p57] at hd; omega
  apply via_flag h.invariant p57 hno cases_p57 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627882269734730058341797213009446035334492594529790117574747037203355485028899088904691515203850422028175502551325638304026997318944386606257440805393859175967097107229893448832990882090630002665896023578772707331767407218939702788920386095644037381547173202992695923966097 cert_p57
  intro b hb z hx hn hq
  simp only [cases_p57, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p57 p59 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p59 h hU
  · have hU : E ≤ pairPlane K p37 := fill hLE (space_le pairIndex (by decide : refines p57 p37 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p37 h hU
  · have hU : E ≤ pairPlane K p60 := fill hLE (space_le pairIndex (by decide : refines p57 p60 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p60 h hU

private def cases_p58 : List Branch := [⟨33,p61⟩, ⟨34,p4⟩]
private theorem cert_p58 : flagCheck 1 p58 cases_p58 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276060603098757860431416935712677568867457537661914579868008257219873926428123737606556700959072583459282173052346227040399117294552632147364489945474616363164140672998387085569323901484679983267010156785975862331919251163288119732444687302790827374174240304326253899415697 = true := by decide +kernel

theorem from_p58 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p58 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p58 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p58] at hd; omega
  apply via_flag h.invariant p58 hno cases_p58 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276060603098757860431416935712677568867457537661914579868008257219873926428123737606556700959072583459282173052346227040399117294552632147364489945474616363164140672998387085569323901484679983267010156785975862331919251163288119732444687302790827374174240304326253899415697 cert_p58
  intro b hb z hx hn hq
  simp only [cases_p58, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p61 := fill hLE (space_le pairIndex (by decide : refines p58 p61 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact line_p58_p61_33 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p58 p4 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p4 h hU

private def cases_p62 : List Branch := [⟨26,p60⟩, ⟨33,p64⟩, ⟨34,p39⟩]
private theorem cert_p62 : flagCheck 1 p62 cases_p62 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276064988356096388902700133845657832921320242937570153142361858456228151748603944795331635086684932176173876892539042163049283798414210050515922200925121182486800557067541374185745223963098195791179053959784182444322996532663596674119277269952584717738742414753927366967441 = true := by decide +kernel

theorem from_p62 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p62 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p62 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p62] at hd; omega
  apply via_flag h.invariant p62 hno cases_p62 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276064988356096388902700133845657832921320242937570153142361858456228151748603944795331635086684932176173876892539042163049283798414210050515922200925121182486800557067541374185745223963098195791179053959784182444322996532663596674119277269952584717738742414753927366967441 cert_p62
  intro b hb z hx hn hq
  simp only [cases_p62, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p60 := fill hLE (space_le pairIndex (by decide : refines p62 p60 = true))
      (by rw [h.dim, dim_p62]) hx hq hn
    exact rational_p60 h hU
  · have hU : E ≤ pairPlane K p64 := fill hLE (space_le pairIndex (by decide : refines p62 p64 = true))
      (by rw [h.dim, dim_p62]) hx hq hn
    exact rational_p64 h hU
  · have hU : E ≤ pairPlane K p39 := fill hLE (space_le pairIndex (by decide : refines p62 p39 = true))
      (by rw [h.dim, dim_p62]) hx hq hn
    exact rational_p39 h hU

private def cases_p63 : List Branch := [⟨25,p2⟩, ⟨26,p37⟩, ⟨33,p1⟩, ⟨36,p39⟩]
private theorem cert_p63 : flagCheck 1 p63 cases_p63 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949322193299101124249050274679650474403199345319285465205406319867592090281320705921512135719286940310889870563484203122809954301225946039640262212317091457958830469278493643718222450741234637204624209668222491873795811148898371275520845303765290012857533234406346817798289 = true := by decide +kernel

theorem from_p63 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p63 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p63 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p63] at hd; omega
  apply via_flag h.invariant p63 hno cases_p63 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949322193299101124249050274679650474403199345319285465205406319867592090281320705921512135719286940310889870563484203122809954301225946039640262212317091457958830469278493643718222450741234637204624209668222491873795811148898371275520845303765290012857533234406346817798289 cert_p63
  intro b hb z hx hn hq
  simp only [cases_p63, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p2 := fill hLE (space_le pairIndex (by decide : refines p63 p2 = true))
      (by rw [h.dim, dim_p63]) hx hq hn
    exact rational_p2 h hU
  · have hU : E ≤ pairPlane K p37 := fill hLE (space_le pairIndex (by decide : refines p63 p37 = true))
      (by rw [h.dim, dim_p63]) hx hq hn
    exact rational_p37 h hU
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p63 p1 = true))
      (by rw [h.dim, dim_p63]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p39 := fill hLE (space_le pairIndex (by decide : refines p63 p39 = true))
      (by rw [h.dim, dim_p63]) hx hq hn
    exact rational_p39 h hU

private def cases_p74 : List Branch := [⟨34,p46⟩, ⟨35,p68⟩]
private theorem cert_p74 : flagCheck 1 p74 cases_p74 500100983156355666573809875143334121735542861759454922271563673337512415035464936254561591040013278751574349355710270076165927624173710048153363873614182974873080730755048174275378410609729421521002854566583905562302939427161436321281042852310127778337777309223962507809096975356865289726733897753818547260325621736910978091521010933173287234060952247265514225809 = true := by decide +kernel

theorem from_p74 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p74 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p74 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p74] at hd; omega
  apply via_flag h.invariant p74 hno cases_p74 500100983156355666573809875143334121735542861759454922271563673337512415035464936254561591040013278751574349355710270076165927624173710048153363873614182974873080730755048174275378410609729421521002854566583905562302939427161436321281042852310127778337777309223962507809096975356865289726733897753818547260325621736910978091521010933173287234060952247265514225809 cert_p74
  intro b hb z hx hn hq
  simp only [cases_p74, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p74 p46 = true))
      (by rw [h.dim, dim_p74]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p68 := fill hLE (space_le pairIndex (by decide : refines p74 p68 = true))
      (by rw [h.dim, dim_p74]) hx hq hn
    exact rational_p68 h hU

private def cases_p75 : List Branch := [⟨24,p68⟩, ⟨26,p79⟩, ⟨31,p80⟩, ⟨33,p64⟩, ⟨34,p51⟩]
private theorem cert_p75 : flagCheck 1 p75 cases_p75 765078921168898649855715437318125220846681823475469770554167726002149145813205477349969840663059065117448333309600878316007168628594633137932741970285249824524510023306679329319819144336567435961742522082788603890432126432514768075724095455722226964277443331815367225266005215048812820325491118023416895051765365888247420769633912893593644579284355985564500113 = true := by decide +kernel

theorem from_p75 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p75 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p75 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p75] at hd; omega
  apply via_flag h.invariant p75 hno cases_p75 765078921168898649855715437318125220846681823475469770554167726002149145813205477349969840663059065117448333309600878316007168628594633137932741970285249824524510023306679329319819144336567435961742522082788603890432126432514768075724095455722226964277443331815367225266005215048812820325491118023416895051765365888247420769633912893593644579284355985564500113 cert_p75
  intro b hb z hx hn hq
  simp only [cases_p75, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p68 := fill hLE (space_le pairIndex (by decide : refines p75 p68 = true))
      (by rw [h.dim, dim_p75]) hx hq hn
    exact rational_p68 h hU
  · have hU : E ≤ pairPlane K p79 := fill hLE (space_le pairIndex (by decide : refines p75 p79 = true))
      (by rw [h.dim, dim_p75]) hx hq hn
    exact rational_p79 h hU
  · have hU : E ≤ pairPlane K p80 := fill hLE (space_le pairIndex (by decide : refines p75 p80 = true))
      (by rw [h.dim, dim_p75]) hx hq hn
    exact rational_p80 h hU
  · have hU : E ≤ pairPlane K p64 := fill hLE (space_le pairIndex (by decide : refines p75 p64 = true))
      (by rw [h.dim, dim_p75]) hx hq hn
    exact rational_p64 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p75 p51 = true))
      (by rw [h.dim, dim_p75]) hx hq hn
    exact rational_p51 h hU

private def cases_p76 : List Branch := [⟨24,p46⟩, ⟨25,p78⟩, ⟨32,p77⟩, ⟨33,p31⟩, ⟨35,p51⟩]
private theorem cert_p76 : flagCheck 1 p76 cases_p76 975265437959349156101679085305050339061067702403992276344657112445253781237540497116185967224331820081824749503322753577300596410184068499244181490405490401327978312358977269065471516766883027645427486103817539745035812889957669553734147839194047421095876144293373133539887367348888460567652876859729927517803412839626535704861212285077066445311286980047274129 = true := by decide +kernel

theorem from_p76 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p76 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p76 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p76] at hd; omega
  apply via_flag h.invariant p76 hno cases_p76 975265437959349156101679085305050339061067702403992276344657112445253781237540497116185967224331820081824749503322753577300596410184068499244181490405490401327978312358977269065471516766883027645427486103817539745035812889957669553734147839194047421095876144293373133539887367348888460567652876859729927517803412839626535704861212285077066445311286980047274129 cert_p76
  intro b hb z hx hn hq
  simp only [cases_p76, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p76 p46 = true))
      (by rw [h.dim, dim_p76]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p78 := fill hLE (space_le pairIndex (by decide : refines p76 p78 = true))
      (by rw [h.dim, dim_p76]) hx hq hn
    exact rational_p78 h hU
  · have hU : E ≤ pairPlane K p77 := fill hLE (space_le pairIndex (by decide : refines p76 p77 = true))
      (by rw [h.dim, dim_p76]) hx hq hn
    exact rational_p77 h hU
  · have hU : E ≤ pairPlane K p31 := fill hLE (space_le pairIndex (by decide : refines p76 p31 = true))
      (by rw [h.dim, dim_p76]) hx hq hn
    exact rational_p31 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p76 p51 = true))
      (by rw [h.dim, dim_p76]) hx hq hn
    exact rational_p51 h hU

private def cases_p85 : List Branch := [⟨21,p86⟩, ⟨37,p59⟩]
private theorem cert_p85 : flagCheck 1 p85 cases_p85 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650233588031547860637443167843707946911743878369556141451970324458307103518075969130660992930538957162539427744488294220600179767116004323367654444772428701391769952934280984620714270692605828885161002796480323686240099738345969583567790932676129628278319840014075166720145 = true := by decide +kernel

theorem from_p85 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p85 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p85 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p85] at hd; omega
  apply via_flag h.invariant p85 hno cases_p85 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650233588031547860637443167843707946911743878369556141451970324458307103518075969130660992930538957162539427744488294220600179767116004323367654444772428701391769952934280984620714270692605828885161002796480323686240099738345969583567790932676129628278319840014075166720145 cert_p85
  intro b hb z hx hn hq
  simp only [cases_p85, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p86 := fill hLE (space_le pairIndex (by decide : refines p85 p86 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p86 h hU
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p85 p59 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p59 h hU

end Second

end OctonionRank.BorderApolarity.Certificate
