import OctonionRank.BorderRank.Certificate.First.Lines

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p17 : List Branch := [⟨25,p19⟩, ⟨38,p20⟩]
private theorem cert_p17 : flagCheck 0 p17 cases_p17 6562242337771061820128438304488116269138304750223954806202710623713148961765727356476953193664050605800322371684741484177260638294147227526262705954369534511315245358596966121145416877551482953600225268765721270967612106377497518206289921645606796031788013046561838212513399433698205033787505260212474027138860938632024654648130317092668968306115697931072110999135161645582616037174173869150835860045860 = true := by decide +kernel

theorem from_p17 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p17 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p17 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p17] at hd; omega
  apply via_flag h.invariant p17 hno cases_p17 6562242337771061820128438304488116269138304750223954806202710623713148961765727356476953193664050605800322371684741484177260638294147227526262705954369534511315245358596966121145416877551482953600225268765721270967612106377497518206289921645606796031788013046561838212513399433698205033787505260212474027138860938632024654648130317092668968306115697931072110999135161645582616037174173869150835860045860 cert_p17
  intro b hb z hx hn hq
  simp only [cases_p17, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p19 := fill hLE (space_le pairIndex (by decide : refines p17 p19 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p19 h hU
  · have hU : E ≤ pairPlane K p20 := fill hLE (space_le pairIndex (by decide : refines p17 p20 = true))
      (by rw [h.dim, dim_p17]) hx hq hn
    exact rational_p20 h hU

private def cases_p18 : List Branch := [⟨29,p20⟩, ⟨34,p22⟩, ⟨37,p21⟩]
private theorem cert_p18 : flagCheck 0 p18 cases_p18 268745132257953266943822704737088287684326234978859473656630761164224638421048753667418245586987759014778041465507374696612722854246040282202995070881508937205540990775223945598758152073292179844417387275471213854581199253152338694604505844590922778258442358828067399978027066296377991932605785843216476051825457697419141906075048302929947518469710701787717209326909363690003660277367307239460 = true := by decide +kernel

theorem from_p18 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p18 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p18 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p18] at hd; omega
  apply via_flag h.invariant p18 hno cases_p18 268745132257953266943822704737088287684326234978859473656630761164224638421048753667418245586987759014778041465507374696612722854246040282202995070881508937205540990775223945598758152073292179844417387275471213854581199253152338694604505844590922778258442358828067399978027066296377991932605785843216476051825457697419141906075048302929947518469710701787717209326909363690003660277367307239460 cert_p18
  intro b hb z hx hn hq
  simp only [cases_p18, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p20 := fill hLE (space_le pairIndex (by decide : refines p18 p20 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p20 h hU
  · have hU : E ≤ pairPlane K p22 := fill hLE (space_le pairIndex (by decide : refines p18 p22 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p22 h hU
  · have hU : E ≤ pairPlane K p21 := fill hLE (space_le pairIndex (by decide : refines p18 p21 = true))
      (by rw [h.dim, dim_p18]) hx hq hn
    exact rational_p21 h hU

private def cases_p23 : List Branch := [⟨32,p26⟩, ⟨34,p6⟩, ⟨36,p5⟩]
private theorem cert_p23 : flagCheck 0 p23 cases_p23 4771441544442071418820469782769910760052900431647762188984420551000337289123189731064379870124993899236816841061256402383138077960713469811396018221036873661748920363810483102538600078358996602135884060881208545477609473744424812958245050866756861402472051203934360226695857018398657862723782913543470217484761852835269410509380448781193720153243684 = true := by decide +kernel

theorem from_p23 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p23 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p23 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p23] at hd; omega
  apply via_flag h.invariant p23 hno cases_p23 4771441544442071418820469782769910760052900431647762188984420551000337289123189731064379870124993899236816841061256402383138077960713469811396018221036873661748920363810483102538600078358996602135884060881208545477609473744424812958245050866756861402472051203934360226695857018398657862723782913543470217484761852835269410509380448781193720153243684 cert_p23
  intro b hb z hx hn hq
  simp only [cases_p23, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p26 := fill hLE (space_le pairIndex (by decide : refines p23 p26 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact line_p23_p26_32 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p23 p6 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p6 h hU
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p23 p5 = true))
      (by rw [h.dim, dim_p23]) hx hq hn
    exact rational_p5 h hU

private def cases_p24 : List Branch := [⟨32,p25⟩, ⟨37,p6⟩]
private theorem cert_p24 : flagCheck 0 p24 cases_p24 268745132257953266943822704737088287684323792000788719316064326078549079240601519139254897253611479844622707822689807498363522252612952518372582023968201603536726311494339136960583803457647798468882790614430905406018502175080981224625778151101619884005759345507274219158744974671283108415281343453027906937222352989932510483278736976744149740351517115412947200418322560167605513560581220597796 = true := by decide +kernel

theorem from_p24 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p24 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p24 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p24] at hd; omega
  apply via_flag h.invariant p24 hno cases_p24 268745132257953266943822704737088287684323792000788719316064326078549079240601519139254897253611479844622707822689807498363522252612952518372582023968201603536726311494339136960583803457647798468882790614430905406018502175080981224625778151101619884005759345507274219158744974671283108415281343453027906937222352989932510483278736976744149740351517115412947200418322560167605513560581220597796 cert_p24
  intro b hb z hx hn hq
  simp only [cases_p24, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p25 := fill hLE (space_le pairIndex (by decide : refines p24 p25 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact line_p24_p25_32 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p24 p6 = true))
      (by rw [h.dim, dim_p24]) hx hq hn
    exact rational_p6 h hU

private def cases_p28 : List Branch := [⟨31,p21⟩, ⟨32,p1⟩, ⟨34,p31⟩, ⟨36,p2⟩]
private theorem cert_p28 : flagCheck 0 p28 cases_p28 4771441544442071418820469782322187346064494270083304336893080778106959365989408637916307913543282442339114426438089259519403441399714145865127130483315753431678474378404525326313945905687717013808957185590451373362488380658653594534194212218409410804896315430423722243919000032417184964163815714240189048356317991233052511919002248700567968557301796 = true := by decide +kernel

theorem from_p28 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p28 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p28 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p28] at hd; omega
  apply via_flag h.invariant p28 hno cases_p28 4771441544442071418820469782322187346064494270083304336893080778106959365989408637916307913543282442339114426438089259519403441399714145865127130483315753431678474378404525326313945905687717013808957185590451373362488380658653594534194212218409410804896315430423722243919000032417184964163815714240189048356317991233052511919002248700567968557301796 cert_p28
  intro b hb z hx hn hq
  simp only [cases_p28, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p21 := fill hLE (space_le pairIndex (by decide : refines p28 p21 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p21 h hU
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p28 p1 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p31 := fill hLE (space_le pairIndex (by decide : refines p28 p31 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p31 h hU
  · have hU : E ≤ pairPlane K p2 := fill hLE (space_le pairIndex (by decide : refines p28 p2 = true))
      (by rw [h.dim, dim_p28]) hx hq hn
    exact rational_p2 h hU

private def cases_p29 : List Branch := [⟨31,p22⟩, ⟨32,p30⟩, ⟨37,p31⟩]
private theorem cert_p29 : flagCheck 0 p29 cases_p29 268745132257953266943822704737088287684323792000788719316064326078549078792878105150848735689153627753282934929311884364582429104540995936661125126265786980369583447759702575961259857188760060747762560543984920000060725950426808553346189824174744593248587230386181133387526550620444460067830745877292133426584370213075524501805838416776950437070347986969085598201423969789405432934829624655908 = true := by decide +kernel

theorem from_p29 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p29 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p29 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p29] at hd; omega
  apply via_flag h.invariant p29 hno cases_p29 268745132257953266943822704737088287684323792000788719316064326078549078792878105150848735689153627753282934929311884364582429104540995936661125126265786980369583447759702575961259857188760060747762560543984920000060725950426808553346189824174744593248587230386181133387526550620444460067830745877292133426584370213075524501805838416776950437070347986969085598201423969789405432934829624655908 cert_p29
  intro b hb z hx hn hq
  simp only [cases_p29, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p22 := fill hLE (space_le pairIndex (by decide : refines p29 p22 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p22 h hU
  · have hU : E ≤ pairPlane K p30 := fill hLE (space_le pairIndex (by decide : refines p29 p30 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p30 h hU
  · have hU : E ≤ pairPlane K p31 := fill hLE (space_le pairIndex (by decide : refines p29 p31 = true))
      (by rw [h.dim, dim_p29]) hx hq hn
    exact rational_p31 h hU

private def cases_p34 : List Branch := [⟨31,p6⟩, ⟨32,p45⟩, ⟨36,p3⟩]
private theorem cert_p34 : flagCheck 0 p34 cases_p34 1943072224140654951900798094922010977839767575222937894235888816932526366960642538478554901955553888935638748021326114401108365879324628165445486629036806171382816320472570639217066243388795439615193968816566044248457910218009022994127756773490661932265429342964108310998148971734723834239385045883417544357355464633438879875108 = true := by decide +kernel

theorem from_p34 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p34 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p34 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p34] at hd; omega
  apply via_flag h.invariant p34 hno cases_p34 1943072224140654951900798094922010977839767575222937894235888816932526366960642538478554901955553888935638748021326114401108365879324628165445486629036806171382816320472570639217066243388795439615193968816566044248457910218009022994127756773490661932265429342964108310998148971734723834239385045883417544357355464633438879875108 cert_p34
  intro b hb z hx hn hq
  simp only [cases_p34, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p6 := fill hLE (space_le pairIndex (by decide : refines p34 p6 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p6 h hU
  · have hU : E ≤ pairPlane K p45 := fill hLE (space_le pairIndex (by decide : refines p34 p45 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact line_p34_p45_32 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p3 := fill hLE (space_le pairIndex (by decide : refines p34 p3 = true))
      (by rw [h.dim, dim_p34]) hx hq hn
    exact rational_p3 h hU

private def cases_p48 : List Branch := [⟨31,p5⟩, ⟨32,p50⟩, ⟨34,p3⟩]
private theorem cert_p48 : flagCheck 0 p48 cases_p48 4771441544442071418820469782324343618013515719547988870100867694932264923349025861592494522284785442276572668516491464730663554582285345572525247082576058423391202609142394258967471472169519428705312512173506306480674487232690470404390606857814300637691333430612292826705530514780911663282413089930334482255056364752700756146794314481588387570516004 = true := by decide +kernel

theorem from_p48 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p48 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p48 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p48] at hd; omega
  apply via_flag h.invariant p48 hno cases_p48 4771441544442071418820469782324343618013515719547988870100867694932264923349025861592494522284785442276572668516491464730663554582285345572525247082576058423391202609142394258967471472169519428705312512173506306480674487232690470404390606857814300637691333430612292826705530514780911663282413089930334482255056364752700756146794314481588387570516004 cert_p48
  intro b hb z hx hn hq
  simp only [cases_p48, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p5 := fill hLE (space_le pairIndex (by decide : refines p48 p5 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact rational_p5 h hU
  · have hU : E ≤ pairPlane K p50 := fill hLE (space_le pairIndex (by decide : refines p48 p50 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact line_p48_p50_32 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p3 := fill hLE (space_le pairIndex (by decide : refines p48 p3 = true))
      (by rw [h.dim, dim_p48]) hx hq hn
    exact rational_p3 h hU

private def cases_p56 : List Branch := [⟨33,p39⟩, ⟨37,p59⟩]
private theorem cert_p56 : flagCheck 0 p56 cases_p56 268745132257953266943822704737088287684328521355771846500086870506513425884730821332706074761454582644872763160131214602989540633026762102781925784073710138164404552217443172118670794546154443634688984675269771020796082846621387312359188829362856943461499975684407657609574652332364154275729003863384366456506759290320328637315457619815757390853029013069203105956118948651481324791719994064932 = true := by decide +kernel

theorem from_p56 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p56 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p56 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p56] at hd; omega
  apply via_flag h.invariant p56 hno cases_p56 268745132257953266943822704737088287684328521355771846500086870506513425884730821332706074761454582644872763160131214602989540633026762102781925784073710138164404552217443172118670794546154443634688984675269771020796082846621387312359188829362856943461499975684407657609574652332364154275729003863384366456506759290320328637315457619815757390853029013069203105956118948651481324791719994064932 cert_p56
  intro b hb z hx hn hq
  simp only [cases_p56, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p39 := fill hLE (space_le pairIndex (by decide : refines p56 p39 = true))
      (by rw [h.dim, dim_p56]) hx hq hn
    exact rational_p39 h hU
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p56 p59 = true))
      (by rw [h.dim, dim_p56]) hx hq hn
    exact rational_p59 h hU

private def cases_p57 : List Branch := [⟨19,p64⟩, ⟨29,p59⟩, ⟨32,p62⟩, ⟨33,p44⟩, ⟨36,p63⟩]
private theorem cert_p57 : flagCheck 0 p57 cases_p57 9237021451611295012938375651682907051405233857587231178567602893047495408598268144615893712232267045963047266183308103125663443433184936903114423387456896645231354635708547809743231490497048591552432611666075893164098758547499452953164570586667690517699797320074056404247642088994789047053957040359413484606202307930717811920121005904179679226495012 = true := by decide +kernel

theorem from_p57 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p57 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p57 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p57] at hd; omega
  apply via_flag h.invariant p57 hno cases_p57 9237021451611295012938375651682907051405233857587231178567602893047495408598268144615893712232267045963047266183308103125663443433184936903114423387456896645231354635708547809743231490497048591552432611666075893164098758547499452953164570586667690517699797320074056404247642088994789047053957040359413484606202307930717811920121005904179679226495012 cert_p57
  intro b hb z hx hn hq
  simp only [cases_p57, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p64 := fill hLE (space_le pairIndex (by decide : refines p57 p64 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p64 h hU
  · have hU : E ≤ pairPlane K p59 := fill hLE (space_le pairIndex (by decide : refines p57 p59 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p59 h hU
  · have hU : E ≤ pairPlane K p62 := fill hLE (space_le pairIndex (by decide : refines p57 p62 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p62 h hU
  · have hU : E ≤ pairPlane K p44 := fill hLE (space_le pairIndex (by decide : refines p57 p44 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p44 h hU
  · have hU : E ≤ pairPlane K p63 := fill hLE (space_le pairIndex (by decide : refines p57 p63 = true))
      (by rw [h.dim, dim_p57]) hx hq hn
    exact rational_p63 h hU

private def cases_p58 : List Branch := [⟨29,p39⟩, ⟨30,p60⟩, ⟨31,p61⟩, ⟨32,p30⟩, ⟨37,p44⟩]
private theorem cert_p58 : flagCheck 0 p58 cases_p58 268745132257953266943822704737088287684323792000788719316064326076606006586400821709666653545709590490298668482903500515071672069213353673367777132283574015702458901349890522498324575193483073280218855138765680828191260445111607685386661743063818334608511687507277160229294840255353516286133028762492544270429072036621458668918030741580241990907023917707083697899162824738472642758648335958052 = true := by decide +kernel

theorem from_p58 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p58 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p58 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p58] at hd; omega
  apply via_flag h.invariant p58 hno cases_p58 268745132257953266943822704737088287684323792000788719316064326076606006586400821709666653545709590490298668482903500515071672069213353673367777132283574015702458901349890522498324575193483073280218855138765680828191260445111607685386661743063818334608511687507277160229294840255353516286133028762492544270429072036621458668918030741580241990907023917707083697899162824738472642758648335958052 cert_p58
  intro b hb z hx hn hq
  simp only [cases_p58, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p39 := fill hLE (space_le pairIndex (by decide : refines p58 p39 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p39 h hU
  · have hU : E ≤ pairPlane K p60 := fill hLE (space_le pairIndex (by decide : refines p58 p60 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p60 h hU
  · have hU : E ≤ pairPlane K p61 := fill hLE (space_le pairIndex (by decide : refines p58 p61 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p61 h hU
  · have hU : E ≤ pairPlane K p30 := fill hLE (space_le pairIndex (by decide : refines p58 p30 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p30 h hU
  · have hU : E ≤ pairPlane K p44 := fill hLE (space_le pairIndex (by decide : refines p58 p44 = true))
      (by rw [h.dim, dim_p58]) hx hq hn
    exact rational_p44 h hU

private def cases_p65 : List Branch := [⟨32,p73⟩, ⟨33,p3⟩]
private theorem cert_p65 : flagCheck 0 p65 cases_p65 9237021451611295012938362708515578756979678874164668132183047160855888680375595030603430876435478286862123816078286744512211880748738314222197911655238208851955572266902743329134361542860184283555667318479739864425840095882781023433045016904250551090831411025717572430144868465385297597534160249418064354350222262445910293945440023723373780759740452 = true := by decide +kernel

theorem from_p65 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p65 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p65 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p65] at hd; omega
  apply via_flag h.invariant p65 hno cases_p65 9237021451611295012938362708515578756979678874164668132183047160855888680375595030603430876435478286862123816078286744512211880748738314222197911655238208851955572266902743329134361542860184283555667318479739864425840095882781023433045016904250551090831411025717572430144868465385297597534160249418064354350222262445910293945440023723373780759740452 cert_p65
  intro b hb z hx hn hq
  simp only [cases_p65, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p73 := fill hLE (space_le pairIndex (by decide : refines p65 p73 = true))
      (by rw [h.dim, dim_p65]) hx hq hn
    exact line_p65_p73_32 h hLE hU z hx hn
  · have hU : E ≤ pairPlane K p3 := fill hLE (space_le pairIndex (by decide : refines p65 p3 = true))
      (by rw [h.dim, dim_p65]) hx hq hn
    exact rational_p3 h hU

private def cases_p77 : List Branch := [⟨29,p80⟩, ⟨33,p51⟩, ⟨34,p74⟩]
private theorem cert_p77 : flagCheck 0 p77 cases_p77 4734126424671626093963248421175672853282553327180455836805084183138641943765766458582194065768706324459708134536760415027452421359081883326192571444845032533301480950122543712870772364464295649380526991804552785884831990775262415026447448833045792227276730309857914941652726813974731243478612802627666287080879850090265492146563699975625550837871280164 = true := by decide +kernel

theorem from_p77 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p77 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p77 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p77] at hd; omega
  apply via_flag h.invariant p77 hno cases_p77 4734126424671626093963248421175672853282553327180455836805084183138641943765766458582194065768706324459708134536760415027452421359081883326192571444845032533301480950122543712870772364464295649380526991804552785884831990775262415026447448833045792227276730309857914941652726813974731243478612802627666287080879850090265492146563699975625550837871280164 cert_p77
  intro b hb z hx hn hq
  simp only [cases_p77, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p80 := fill hLE (space_le pairIndex (by decide : refines p77 p80 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p80 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p77 p51 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p51 h hU
  · have hU : E ≤ pairPlane K p74 := fill hLE (space_le pairIndex (by decide : refines p77 p74 = true))
      (by rw [h.dim, dim_p77]) hx hq hn
    exact rational_p74 h hU

private def cases_p78 : List Branch := [⟨32,p62⟩, ⟨33,p46⟩, ⟨36,p74⟩]
private theorem cert_p78 : flagCheck 0 p78 cases_p78 9237021451611295012938362708513422485030657424699983599693762755463082255212271983620506151478257740681430288940801546578348048638994178197384662633326756252406124900074172684310913652200075586525413839279224242622856031571134991109162201984816336643791601453564814484957429746865084238415550770369214817154047415401534224708897016225277205320564772 = true := by decide +kernel

theorem from_p78 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p78 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p78 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p78] at hd; omega
  apply via_flag h.invariant p78 hno cases_p78 9237021451611295012938362708513422485030657424699983599693762755463082255212271983620506151478257740681430288940801546578348048638994178197384662633326756252406124900074172684310913652200075586525413839279224242622856031571134991109162201984816336643791601453564814484957429746865084238415550770369214817154047415401534224708897016225277205320564772 cert_p78
  intro b hb z hx hn hq
  simp only [cases_p78, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p62 := fill hLE (space_le pairIndex (by decide : refines p78 p62 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p62 h hU
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p78 p46 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p74 := fill hLE (space_le pairIndex (by decide : refines p78 p74 = true))
      (by rw [h.dim, dim_p78]) hx hq hn
    exact rational_p74 h hU

private def cases_p79 : List Branch := [⟨31,p4⟩, ⟨32,p1⟩, ⟨34,p46⟩, ⟨36,p51⟩]
private theorem cert_p79 : flagCheck 0 p79 cases_p79 4771441544442071418820469782322187346064494270083304336932997584297653762222536092177044684864631467547823577268140204368147679237093427180826289793168467453465323315288375231193394665455588887023740621556148001768888494117675308064544966647296670548549382565314600723785616241519602371941592819609149931506460409370567632751849418605174848755859492 = true := by decide +kernel

theorem from_p79 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p79 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p79 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p79] at hd; omega
  apply via_flag h.invariant p79 hno cases_p79 4771441544442071418820469782322187346064494270083304336932997584297653762222536092177044684864631467547823577268140204368147679237093427180826289793168467453465323315288375231193394665455588887023740621556148001768888494117675308064544966647296670548549382565314600723785616241519602371941592819609149931506460409370567632751849418605174848755859492 cert_p79
  intro b hb z hx hn hq
  simp only [cases_p79, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hU : E ≤ pairPlane K p4 := fill hLE (space_le pairIndex (by decide : refines p79 p4 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p4 h hU
  · have hU : E ≤ pairPlane K p1 := fill hLE (space_le pairIndex (by decide : refines p79 p1 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p1 h hU
  · have hU : E ≤ pairPlane K p46 := fill hLE (space_le pairIndex (by decide : refines p79 p46 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p46 h hU
  · have hU : E ≤ pairPlane K p51 := fill hLE (space_le pairIndex (by decide : refines p79 p51 = true))
      (by rw [h.dim, dim_p79]) hx hq hn
    exact rational_p51 h hU

private def cases_p85 : List Branch := [⟨25,p86⟩, ⟨35,p80⟩]
private theorem cert_p85 : flagCheck 0 p85 cases_p85 41309575311814618095407964375950575500158184760198174224355941251202167351439928712418645070946869850756644383056395947005970543713556741251331320040199805465770036004044935374068585693351837832162323197966466700896579656989168876417339794260455248621735980159761115183171928578781619835692208150249809842198272116677096299151322640122633514945343061764623859585214578724 = true := by decide +kernel

theorem from_p85 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hLE : pairPlane K p85 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p85 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p85] at hd; omega
  apply via_flag h.invariant p85 hno cases_p85 41309575311814618095407964375950575500158184760198174224355941251202167351439928712418645070946869850756644383056395947005970543713556741251331320040199805465770036004044935374068585693351837832162323197966466700896579656989168876417339794260455248621735980159761115183171928578781619835692208150249809842198272116677096299151322640122633514945343061764623859585214578724 cert_p85
  intro b hb z hx hn hq
  simp only [cases_p85, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU : E ≤ pairPlane K p86 := fill hLE (space_le pairIndex (by decide : refines p85 p86 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p86 h hU
  · have hU : E ≤ pairPlane K p80 := fill hLE (space_le pairIndex (by decide : refines p85 p80 = true))
      (by rw [h.dim, dim_p85]) hx hq hn
    exact rational_p80 h hU

end First

end OctonionRank.BorderApolarity.Certificate
