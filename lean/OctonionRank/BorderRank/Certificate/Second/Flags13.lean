import OctonionRank.BorderRank.Certificate.Second.Flags14

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

private def cases_p15 : List Branch := [⟨24,p17⟩, ⟨38,p18⟩]
private theorem cert_p15 : flagCheck 1 p15 cases_p15 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679606866104962289016079439209166944815832116262036907752679672882250855254667252111238359523788687068090338957523259307516645090440321136722553830112450157939046308885933740857970680487011510847252418292843621619197180148723618441609441345425983410816994874439851627774097 = true := by decide +kernel

theorem from_p15 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p15 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p15 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p15] at hd; omega
  apply via_flag h.invariant p15 hno cases_p15 327405237270795882138957838595655317422711080040650295255544411774121170234617495581533052903452519542548242765299424341679606866104962289016079439209166944815832116262036907752679672882250855254667252111238359523788687068090338957523259307516645090440321136722553830112450157939046308885933740857970680487011510847252418292843621619197180148723618441609441345425983410816994874439851627774097 cert_p15
  intro b hb z hx hn hq
  simp only [cases_p15, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p17 h (fill (space_le pairIndex (by decide : refines p15 p17 = true)) hLE (by rw [dim_p17, dim_p15]) hq hx hn)
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p15 p18 = true)) hLE (by rw [dim_p18, dim_p15]) hq hx hn)

private def cases_p16 : List Branch := [⟨33,p18⟩, ⟨35,p23⟩, ⟨36,p24⟩]
private theorem cert_p16 : flagCheck 1 p16 cases_p16 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977605972482274258156934761252935678307530995714129897688703792062342660981235536373563143250773700034174075000810104393747789408239662301807353496789064571938114582897226800195647223184342435980835619457501527186177024206192550855330004872188748914523623627685247244566673 = true := by decide +kernel

theorem from_p16 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p16 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p16 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p16] at hd; omega
  apply via_flag h.invariant p16 hno cases_p16 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977605972482274258156934761252935678307530995714129897688703792062342660981235536373563143250773700034174075000810104393747789408239662301807353496789064571938114582897226800195647223184342435980835619457501527186177024206192550855330004872188748914523623627685247244566673 cert_p16
  intro b hb z hx hn hq
  simp only [cases_p16, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p16 p18 = true)) hLE (by rw [dim_p18, dim_p16]) hq hx hn)
  · exact from_p23 h (fill (space_le pairIndex (by decide : refines p16 p23 = true)) hLE (by rw [dim_p23, dim_p16]) hq hx hn)
  · exact from_p24 h (fill (space_le pairIndex (by decide : refines p16 p24 = true)) hLE (by rw [dim_p24, dim_p16]) hq hx hn)

private def cases_p27 : List Branch := [⟨25,p18⟩, ⟨35,p28⟩, ⟨36,p29⟩]
private theorem cert_p27 : flagCheck 1 p27 cases_p27 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977609713415626250484064432270530471866002654665175633960387475814650182498093371667974044303656011703120595276133137066951812565636858835370919492394755012720877102623672025065018244791369668318671049446894163086293276485119950697534915238677942790400734580429879477534865 = true := by decide +kernel

theorem from_p27 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p27 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p27 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p27] at hd; omega
  apply via_flag h.invariant p27 hno cases_p27 499794110841824864745209727637332094763286004252230756377863313704080013603522056546410683977609713415626250484064432270530471866002654665175633960387475814650182498093371667974044303656011703120595276133137066951812565636858835370919492394755012720877102623672025065018244791369668318671049446894163086293276485119950697534915238677942790400734580429879477534865 cert_p27
  intro b hb z hx hn hq
  simp only [cases_p27, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p18 h (fill (space_le pairIndex (by decide : refines p27 p18 = true)) hLE (by rw [dim_p18, dim_p27]) hq hx hn)
  · exact from_p28 h (fill (space_le pairIndex (by decide : refines p27 p28 = true)) hLE (by rw [dim_p28, dim_p27]) hq hx hn)
  · exact from_p29 h (fill (space_le pairIndex (by decide : refines p27 p29 = true)) hLE (by rw [dim_p29, dim_p27]) hq hx hn)

private def cases_p32_p1 : List Branch := [⟨25,p23⟩, ⟨26,p34⟩, ⟨36,p35⟩]
private theorem cert_p32_p1 : flagCheck 1 p1 cases_p32_p1 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949322201171303090529767623021887126129513867926125092771170540343157121849637859326535643111950536697459428568137582343431669472598055087748803242761877089599675662372310341300900711674567045817984749537057596998078475271301460869640062384215301784283681596708211753222289 = true := by decide +kernel

private theorem after_p32_p1 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p32 ≤ E) (hno : ¬ E ≤ pairPlane K p1) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 1 33) z₀ ∈ E) (hn₀ : param (blocks 1 33) z₀ ∉ pairPlane K p32)
    (ht₀ : param (blocks 1 33) z₀ ∈ pairPlane K p1) : Fits E := by
  apply via_flag h.invariant p1 hno cases_p32_p1 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949322201171303090529767623021887126129513867926125092771170540343157121849637859326535643111950536697459428568137582343431669472598055087748803242761877089599675662372310341300900711674567045817984749537057596998078475271301460869640062384215301784283681596708211753222289 cert_p32_p1
  intro b hb z hx hn hq
  simp only [cases_p32_p1, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 1 25) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p23 ≤ E := fill (space_le pairIndex (by decide : refines p32 p23 = true)) hLE (by rw [dim_p23, dim_p32]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p23 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p23 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p23, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p25 := fill hL (space_le pairIndex (by decide : refines p23 p25 = true)) (by rw [h.dim, dim_p23])
      hx₀ ((space_le pairIndex (by decide : refines p1 p25 = true)) ht₀) hnot
    exact line_p23_p25_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 26) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p34 ≤ E := fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p34 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p34 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p34, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p36 := fill hL (space_le pairIndex (by decide : refines p34 p36 = true)) (by rw [h.dim, dim_p34])
      hx₀ ((space_le pairIndex (by decide : refines p1 p36 = true)) ht₀) hnot
    exact line_p34_p36_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 36) z ∈ pairPlane K p32) => hn ((space_le pairIndex (by decide : refines p32 p1 = true)) hy)
    have hL : pairPlane K p35 ≤ E := fill (space_le pairIndex (by decide : refines p32 p35 = true)) hLE (by rw [dim_p35, dim_p32]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p35 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p32 p35 = true)) (space_le pairIndex (by decide : refines p32 p1 = true)) (by rw [dim_p35, dim_p32]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p38 := fill hL (space_le pairIndex (by decide : refines p35 p38 = true)) (by rw [h.dim, dim_p35])
      hx₀ ((space_le pairIndex (by decide : refines p1 p38 = true)) ht₀) hnot
    exact line_p35_p38_33 h hL hU z₀ hx₀ hnot

private def cases_p32 : List Branch := [⟨25,p23⟩, ⟨26,p34⟩, ⟨33,p1⟩, ⟨36,p35⟩]
private theorem cert_p32 : flagCheck 1 p32 cases_p32 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 = true := by decide +kernel

theorem from_p32 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p32 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p32 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p32] at hd; omega
  apply via_flag h.invariant p32 hno cases_p32 458206606638096821255779792852809726301247728648941184773902181972898708640059088383541949317808041762595777767076546670210349336640043629891931052718631237864960840498732737201591674591593998166723291388000159787797364368136488829956866586638636170585209339355101801128262816424680455312494414171761392065779522894333846255336603532669293031123978673350246545 cert_p32
  intro b hb z hx hn hq
  simp only [cases_p32, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact from_p23 h (fill (space_le pairIndex (by decide : refines p32 p23 = true)) hLE (by rw [dim_p23, dim_p32]) hq hx hn)
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p32 p34 = true)) hLE (by rw [dim_p34, dim_p32]) hq hx hn)
  · by_cases hsub : E ≤ pairPlane K p1
    · exact rational_p1 h hsub
    · exact after_p32_p1 h hLE hsub z hx hn hq
  · exact from_p35 h (fill (space_le pairIndex (by decide : refines p32 p35 = true)) hLE (by rw [dim_p35, dim_p32]) hq hx hn)

private def cases_p33_p31 : List Branch := [⟨24,p43⟩, ⟨25,p24⟩, ⟨32,p44⟩, ⟨35,p35⟩]
private theorem cert_p33_p31 : flagCheck 1 p31 cases_p33_p31 975265437959349156101679085305050455644765607414908447381976822541622641782170761262046140799521350392153450682567702052721439606857736615762234992521346190583439009188979503861481001543029720850636282146339875529582401627049761724180165806859349066645232937629697360557696797489856072709069626010873182076405463492473811050651416814383462933033275429260099729 = true := by decide +kernel

private theorem after_p33_p31 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p33 ≤ E) (hno : ¬ E ≤ pairPlane K p31) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 1 33) z₀ ∈ E) (hn₀ : param (blocks 1 33) z₀ ∉ pairPlane K p33)
    (ht₀ : param (blocks 1 33) z₀ ∈ pairPlane K p31) : Fits E := by
  apply via_flag h.invariant p31 hno cases_p33_p31 975265437959349156101679085305050455644765607414908447381976822541622641782170761262046140799521350392153450682567702052721439606857736615762234992521346190583439009188979503861481001543029720850636282146339875529582401627049761724180165806859349066645232937629697360557696797489856072709069626010873182076405463492473811050651416814383462933033275429260099729 cert_p33_p31
  intro b hb z hx hn hq
  simp only [cases_p33_p31, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 1 24) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p31 = true)) hy)
    have hL : pairPlane K p43 ≤ E := fill (space_le pairIndex (by decide : refines p33 p43 = true)) hLE (by rw [dim_p43, dim_p33]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p43 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p43 = true)) (space_le pairIndex (by decide : refines p33 p31 = true)) (by rw [dim_p43, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p45 := fill hL (space_le pairIndex (by decide : refines p43 p45 = true)) (by rw [h.dim, dim_p43])
      hx₀ ((space_le pairIndex (by decide : refines p31 p45 = true)) ht₀) hnot
    exact line_p43_p45_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 25) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p31 = true)) hy)
    have hL : pairPlane K p24 ≤ E := fill (space_le pairIndex (by decide : refines p33 p24 = true)) hLE (by rw [dim_p24, dim_p33]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p24 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p24 = true)) (space_le pairIndex (by decide : refines p33 p31 = true)) (by rw [dim_p24, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p26 := fill hL (space_le pairIndex (by decide : refines p24 p26 = true)) (by rw [h.dim, dim_p24])
      hx₀ ((space_le pairIndex (by decide : refines p31 p26 = true)) ht₀) hnot
    exact line_p24_p26_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 32) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p31 = true)) hy)
    have hL : pairPlane K p44 ≤ E := fill (space_le pairIndex (by decide : refines p33 p44 = true)) hLE (by rw [dim_p44, dim_p33]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p44 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p44 = true)) (space_le pairIndex (by decide : refines p33 p31 = true)) (by rw [dim_p44, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p48 := fill hL (space_le pairIndex (by decide : refines p44 p48 = true)) (by rw [h.dim, dim_p44])
      hx₀ ((space_le pairIndex (by decide : refines p31 p48 = true)) ht₀) hnot
    exact line_p44_p48_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 35) z ∈ pairPlane K p33) => hn ((space_le pairIndex (by decide : refines p33 p31 = true)) hy)
    have hL : pairPlane K p35 ≤ E := fill (space_le pairIndex (by decide : refines p33 p35 = true)) hLE (by rw [dim_p35, dim_p33]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p35 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p33 p35 = true)) (space_le pairIndex (by decide : refines p33 p31 = true)) (by rw [dim_p35, dim_p33]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p42 := fill hL (space_le pairIndex (by decide : refines p35 p42 = true)) (by rw [h.dim, dim_p35])
      hx₀ ((space_le pairIndex (by decide : refines p31 p42 = true)) ht₀) hnot
    exact line_p35_p42_33 h hL hU z₀ hx₀ hnot

private def cases_p33 : List Branch := [⟨25,p24⟩, ⟨33,p31⟩, ⟨35,p35⟩]
private theorem cert_p33 : flagCheck 1 p33 cases_p33 975265437969993141085434475393183975568209498868781907936015811479987780414880524532705967974385817013742955243874580054660776534838444299986550114971527225243714409960914110410488551943026945265759688164075358172811626336654068721786312356505941928041699799019300265677835423502801838371344034922595945720731360462120556035125383042283408634717586444907446417 = true := by decide +kernel

theorem from_p33 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p33 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p33 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p33] at hd; omega
  apply via_flag h.invariant p33 hno cases_p33 975265437969993141085434475393183975568209498868781907936015811479987780414880524532705967974385817013742955243874580054660776534838444299986550114971527225243714409960914110410488551943026945265759688164075358172811626336654068721786312356505941928041699799019300265677835423502801838371344034922595945720731360462120556035125383042283408634717586444907446417 cert_p33
  intro b hb z hx hn hq
  simp only [cases_p33, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p24 h (fill (space_le pairIndex (by decide : refines p33 p24 = true)) hLE (by rw [dim_p24, dim_p33]) hq hx hn)
  · by_cases hsub : E ≤ pairPlane K p31
    · exact rational_p31 h hsub
    · exact after_p33_p31 h hLE hsub z hx hn hq
  · exact from_p35 h (fill (space_le pairIndex (by decide : refines p33 p35 = true)) hLE (by rw [dim_p35, dim_p33]) hq hx hn)

private def cases_p54 : List Branch := [⟨33,p57⟩, ⟨34,p34⟩, ⟨36,p58⟩]
private theorem cert_p54 : flagCheck 1 p54 cases_p54 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627884333385242307034165776836730865477486808777157446174442849549875120473830951111173837146256233189065716123181080714685899203114540913622820690311743796824819405615377819946600916198120926206681386954682505031722110922175221349708428433131923190283409490252777555755153 = true := by decide +kernel

theorem from_p54 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p54 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p54 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p54] at hd; omega
  apply via_flag h.invariant p54 hno cases_p54 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627884333385242307034165776836730865477486808777157446174442849549875120473830951111173837146256233189065716123181080714685899203114540913622820690311743796824819405615377819946600916198120926206681386954682505031722110922175221349708428433131923190283409490252777555755153 cert_p54
  intro b hb z hx hn hq
  simp only [cases_p54, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p57 h (fill (space_le pairIndex (by decide : refines p54 p57 = true)) hLE (by rw [dim_p57, dim_p54]) hq hx hn)
  · exact from_p34 h (fill (space_le pairIndex (by decide : refines p54 p34 = true)) hLE (by rw [dim_p34, dim_p54]) hq hx hn)
  · exact from_p58 h (fill (space_le pairIndex (by decide : refines p54 p58 = true)) hLE (by rw [dim_p58, dim_p54]) hq hx hn)

private def cases_p55 : List Branch := [⟨26,p57⟩, ⟨34,p63⟩, ⟨36,p62⟩]
private theorem cert_p55 : flagCheck 1 p55 cases_p55 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627888718642580835505448974969711129531349514052813019448796450786229345794311158299948771273868581905957419963373895837336065706976118816774252945762248616147479289684532108563022238676539138730850284128490825144125856291550698291383018400293680533847911600680451023306897 = true := by decide +kernel

theorem from_p55 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p55 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p55 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p55] at hd; omega
  apply via_flag h.invariant p55 hno cases_p55 392178614239413923382288622378050266977744535687606636904205039755089749434389771929676315627888718642580835505448974969711129531349514052813019448796450786229345794311158299948771273868581905957419963373895837336065706976118816774252945762248616147479289684532108563022238676539138730850284128490825144125856291550698291383018400293680533847911600680451023306897 cert_p55
  intro b hb z hx hn hq
  simp only [cases_p55, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p57 h (fill (space_le pairIndex (by decide : refines p55 p57 = true)) hLE (by rw [dim_p57, dim_p55]) hq hx hn)
  · exact from_p63 h (fill (space_le pairIndex (by decide : refines p55 p63 = true)) hLE (by rw [dim_p63, dim_p55]) hq hx hn)
  · exact from_p62 h (fill (space_le pairIndex (by decide : refines p55 p62 = true)) hLE (by rw [dim_p62, dim_p55]) hq hx hn)

private def cases_p56_p64 : List Branch := [⟨24,p65⟩, ⟨26,p58⟩, ⟨31,p66⟩, ⟨34,p35⟩]
private theorem cert_p56_p64 : flagCheck 1 p64 cases_p56_p64 765078921168898649855715437318125220846681823475469770554167726002149145813205477349969840663067630073187646730075874669484246858795229379447533521757127239278856352369583994895862362329436023640851584959380640316538579287159110168365219382489452203847529404382337179213900680709384156592868410617792114590330540449725822477817442506400956228702540414614241425 = true := by decide +kernel

private theorem after_p56_p64 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p56 ≤ E) (hno : ¬ E ≤ pairPlane K p64) (z₀ : Fin 4 → K)
    (hx₀ : param (blocks 1 33) z₀ ∈ E) (hn₀ : param (blocks 1 33) z₀ ∉ pairPlane K p56)
    (ht₀ : param (blocks 1 33) z₀ ∈ pairPlane K p64) : Fits E := by
  apply via_flag h.invariant p64 hno cases_p56_p64 765078921168898649855715437318125220846681823475469770554167726002149145813205477349969840663067630073187646730075874669484246858795229379447533521757127239278856352369583994895862362329436023640851584959380640316538579287159110168365219382489452203847529404382337179213900680709384156592868410617792114590330540449725822477817442506400956228702540414614241425 cert_p56_p64
  intro b hb z hx hn hq
  simp only [cases_p56_p64, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hnotL := fun (hy : param (blocks 1 24) z ∈ pairPlane K p56) => hn ((space_le pairIndex (by decide : refines p56 p64 = true)) hy)
    have hL : pairPlane K p65 ≤ E := fill (space_le pairIndex (by decide : refines p56 p65 = true)) hLE (by rw [dim_p65, dim_p56]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p65 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p56 p65 = true)) (space_le pairIndex (by decide : refines p56 p64 = true)) (by rw [dim_p65, dim_p56]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p67 := fill hL (space_le pairIndex (by decide : refines p65 p67 = true)) (by rw [h.dim, dim_p65])
      hx₀ ((space_le pairIndex (by decide : refines p64 p67 = true)) ht₀) hnot
    exact line_p65_p67_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 26) z ∈ pairPlane K p56) => hn ((space_le pairIndex (by decide : refines p56 p64 = true)) hy)
    have hL : pairPlane K p58 ≤ E := fill (space_le pairIndex (by decide : refines p56 p58 = true)) hLE (by rw [dim_p58, dim_p56]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p58 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p56 p58 = true)) (space_le pairIndex (by decide : refines p56 p64 = true)) (by rw [dim_p58, dim_p56]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p61 := fill hL (space_le pairIndex (by decide : refines p58 p61 = true)) (by rw [h.dim, dim_p58])
      hx₀ ((space_le pairIndex (by decide : refines p64 p61 = true)) ht₀) hnot
    exact line_p58_p61_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 31) z ∈ pairPlane K p56) => hn ((space_le pairIndex (by decide : refines p56 p64 = true)) hy)
    have hL : pairPlane K p66 ≤ E := fill (space_le pairIndex (by decide : refines p56 p66 = true)) hLE (by rw [dim_p66, dim_p56]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p66 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p56 p66 = true)) (space_le pairIndex (by decide : refines p56 p64 = true)) (by rw [dim_p66, dim_p56]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p70 := fill hL (space_le pairIndex (by decide : refines p66 p70 = true)) (by rw [h.dim, dim_p66])
      hx₀ ((space_le pairIndex (by decide : refines p64 p70 = true)) ht₀) hnot
    exact line_p66_p70_33 h hL hU z₀ hx₀ hnot
  · have hnotL := fun (hy : param (blocks 1 34) z ∈ pairPlane K p56) => hn ((space_le pairIndex (by decide : refines p56 p64 = true)) hy)
    have hL : pairPlane K p35 ≤ E := fill (space_le pairIndex (by decide : refines p56 p35 = true)) hLE (by rw [dim_p35, dim_p56]) hq hx hnotL
    have hnot : param (blocks 1 33) z₀ ∉ pairPlane K p35 := fun hbad =>
      hn (fill (space_le pairIndex (by decide : refines p56 p35 = true)) (space_le pairIndex (by decide : refines p56 p64 = true)) (by rw [dim_p35, dim_p56]) hbad ht₀ hn₀ hq)
    have hU : E ≤ pairPlane K p41 := fill hL (space_le pairIndex (by decide : refines p35 p41 = true)) (by rw [h.dim, dim_p35])
      hx₀ ((space_le pairIndex (by decide : refines p64 p41 = true)) ht₀) hnot
    exact line_p35_p41_33 h hL hU z₀ hx₀ hnot

private def cases_p56 : List Branch := [⟨26,p58⟩, ⟨33,p64⟩, ⟨34,p35⟩]
private theorem cert_p56 : flagCheck 1 p56 cases_p56 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276060603098757860431416935712677568867457537661914579868008257219873926428123737606556700959072583459282173052346227040399117294552632147364489945474616363164140672998387085569323901484679983267010156785975862331919251163288119732444687302790827374174240304326253899415697 = true := by decide +kernel

theorem from_p56 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p56 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p56 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p56] at hd; omega
  apply via_flag h.invariant p56 hno cases_p56 765078921168409271235984522299060439408351590058633991964314289012898577402371438952080276060603098757860431416935712677568867457537661914579868008257219873926428123737606556700959072583459282173052346227040399117294552632147364489945474616363164140672998387085569323901484679983267010156785975862331919251163288119732444687302790827374174240304326253899415697 cert_p56
  intro b hb z hx hn hq
  simp only [cases_p56, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p58 h (fill (space_le pairIndex (by decide : refines p56 p58 = true)) hLE (by rw [dim_p58, dim_p56]) hq hx hn)
  · by_cases hsub : E ≤ pairPlane K p64
    · exact rational_p64 h hsub
    · exact after_p56_p64 h hLE hsub z hx hn hq
  · exact from_p35 h (fill (space_le pairIndex (by decide : refines p56 p35 = true)) hLE (by rw [dim_p35, dim_p56]) hq hx hn)

private def cases_p73 : List Branch := [⟨24,p74⟩, ⟨34,p76⟩, ⟨35,p75⟩]
private theorem cert_p73 : flagCheck 1 p73 cases_p73 500100983156355666573809875143334121735542861759454922271563673337512415035464936254561591040013278751574349355710270076165927624173710048153363873614182974873080730755048174275378410609729421521002854566583905562302939427161436321281042852310127778337777309223962507809096975356865289726733897753818547260325621736910978091521010933173287234060952247265514225809 = true := by decide +kernel

theorem from_p73 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p73 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p73 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p73] at hd; omega
  apply via_flag h.invariant p73 hno cases_p73 500100983156355666573809875143334121735542861759454922271563673337512415035464936254561591040013278751574349355710270076165927624173710048153363873614182974873080730755048174275378410609729421521002854566583905562302939427161436321281042852310127778337777309223962507809096975356865289726733897753818547260325621736910978091521010933173287234060952247265514225809 cert_p73
  intro b hb z hx hn hq
  simp only [cases_p73, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact from_p74 h (fill (space_le pairIndex (by decide : refines p73 p74 = true)) hLE (by rw [dim_p74, dim_p73]) hq hx hn)
  · exact from_p76 h (fill (space_le pairIndex (by decide : refines p73 p76 = true)) hLE (by rw [dim_p76, dim_p73]) hq hx hn)
  · exact from_p75 h (fill (space_le pairIndex (by decide : refines p73 p75 = true)) hLE (by rw [dim_p75, dim_p73]) hq hx hn)

private def cases_p84 : List Branch := [⟨24,p85⟩, ⟨37,p57⟩]
private theorem cert_p84 : flagCheck 1 p84 cases_p84 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650233588031547860637443167843707946923163619262235543613075536708129098876087401340314994440848646809744798783342025205117747263056217072742210758881513451743915781396273016228781656280080616902221771929473687772753269829969895894285616081120410328734106036653175907287185 = true := by decide +kernel

theorem from_p84 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hLE : pairPlane K p84 ≤ E) : Fits E := by
  have hno : ¬ E ≤ pairPlane K p84 := fun he => by
    have hd := finrank_mono he; rw [h.dim, dim_p84] at hd; omega
  apply via_flag h.invariant p84 hno cases_p84 246918116440048433080398821877904887102225780804014256075629084207082177168301187062664515132663907537723336289261416176650233588031547860637443167843707946923163619262235543613075536708129098876087401340314994440848646809744798783342025205117747263056217072742210758881513451743915781396273016228781656280080616902221771929473687772753269829969895894285616081120410328734106036653175907287185 cert_p84
  intro b hb z hx hn hq
  simp only [cases_p84, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact from_p85 h (fill (space_le pairIndex (by decide : refines p84 p85 = true)) hLE (by rw [dim_p85, dim_p84]) hq hx hn)
  · exact from_p57 h (fill (space_le pairIndex (by decide : refines p84 p57 = true)) hLE (by rw [dim_p57, dim_p84]) hq hx hn)

end Second

end OctonionRank.BorderApolarity.Certificate
