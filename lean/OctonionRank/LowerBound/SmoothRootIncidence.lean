import OctonionRank.LowerBound.SmoothRootGraph

namespace OctonionRank

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem smooth_root_incidence_short_and_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zeros : V → Finset ι) (hLabels : Fintype.card ι = 12)
    (hRoots : ∀ i : ι, (Finset.univ.filter fun v => i ∈ zeros v).card = 2)
    (hDegrees : ∀ v, (zeros v).card = 2 ∨ (zeros v).card = 3 ∨
      (zeros v).card = 4 ∨ (zeros v).card = 8)
    (hQuartic : ∃ v, (zeros v).card = 4)
    (hTwo : ∀ v w, (zeros v).card = 2 → (zeros w).card = 4 → 1 ≤ (zeros v ∩ zeros w).card)
    (hThree : ∀ v w, (zeros v).card = 3 → (zeros w).card = 4 → 2 ≤ (zeros v ∩ zeros w).card)
    (hQQ : ∀ v w, v ≠ w → (zeros v).card = 4 → (zeros w).card = 4 →
      (zeros v ∩ zeros w).card = 0 ∨ (zeros v ∩ zeros w).card = 3)
    (hShort : ∀ v w, v ≠ w → (zeros v).card = 8 → (zeros w).card = 8 →
      Disjoint (Finset.univ \ zeros v) (Finset.univ \ zeros w)) :
    ∃ p q x : V, p ≠ q ∧ (zeros p).card = 8 ∧ (zeros q).card = 8 ∧ (zeros x).card = 4 ∧
      (zeros p ∩ zeros q).card = 4 ∧ zeros p ∩ zeros q ⊆ Finset.univ \ zeros x := by
  classical
  let m (v w : V) := if v = w then 0 else (zeros v ∩ zeros w).card
  let d (v : V) := (zeros v).card
  let J (i : ι) := Finset.univ.filter fun v => i ∈ zeros v
  have hm (v w : V) : m v w = m w v := by
    simp [m, eq_comm, Finset.inter_comm]
  have hloop (v : V) : m v v = 0 := by simp [m]
  have hdd (v : V) : (zeros v).card = ∑ i : ι, (if i ∈ zeros v then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp
  have hdeg (v : V) : d v = ∑ w, m v w := by
    have hTerm (w : V) : m v w = ∑ i : ι,
        (if w ≠ v ∧ i ∈ zeros v ∧ i ∈ zeros w then 1 else 0) := by
      by_cases h : v = w
      · simp [m,h]
      · rw [← Finset.sum_filter]
        simp [m, h, Ne.symm h, Finset.filter_and]
    simp_rw [hTerm]
    rw [Finset.sum_comm, show d v = _ from hdd v]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ zeros v
    · have he : (Finset.univ.filter fun w => w ≠ v ∧ i ∈ zeros w) = (J i).erase v := by
        ext w
        simp [J]
      rw [← Finset.sum_filter]
      simp only [hi, true_and, ite_true, Finset.sum_const]
      rw [he, Finset.card_erase_of_mem (by simp [J,hi]), hRoots i]
      decide
    · simp [hi]
  have hSum : ∑ v, d v = 24 := by
    change ∑ v, (zeros v).card = 24
    simp_rw [hdd]
    rw [Finset.sum_comm]
    have hTerms (i : ι) : (∑ v : V, if i ∈ zeros v then 1 else 0) = 2 := by
      rw [← Finset.sum_filter]
      simpa using hRoots i
    simp [hTerms,hLabels]
  have hHH (v w : V) (hn : v ≠ w) (hv : d v = 8) (hw : d w = 8) :
      (zeros v ∩ zeros w).card = 4 := by
    have hFull : zeros v ∪ zeros w = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra! hi
      have hie : i ∉ zeros v ∧ i ∉ zeros w := by simpa using hi
      have hV : i ∈ Finset.univ \ zeros v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hie.1⟩
      have hW : i ∈ Finset.univ \ zeros w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hie.2⟩
      exact Finset.disjoint_left.mp (hShort v w hn hv hw) hV hW
    have hCard := Finset.card_union_add_card_inter (zeros v) (zeros w)
    rw [hFull, Finset.card_univ, hLabels] at hCard
    change (zeros v).card = 8 at hv
    change (zeros w).card = 8 at hw
    omega
  have hGraph := smooth_root_graph_degrees m hm hloop d hdeg hSum hDegrees hQuartic
    (fun v w hv hw => by
      have hne : v ≠ w := by intro h; rw [h] at hv; omega
      simpa [m, hne] using hTwo v w hv hw)
    (fun v w hv hw => by
      have hne : v ≠ w := by intro h; rw [h] at hv; omega
      simpa [m, hne] using hThree v w hv hw)
    (fun v w hv hw => by
      by_cases hne : v = w
      · exact Or.inl (by simp [m,hne])
      · simpa [m,hne] using hQQ v w hne hv hw)
    (fun v w h hv hw => by simpa [m,h] using hHH v w h hv hw)
  obtain ⟨p,q,hpq,hP⟩ := Finset.card_eq_two.mp hGraph.2.2.2
  have hp : (zeros p).card = 8 := by
    have h : p ∈ Finset.univ.filter fun v => d v = 8 := by rw [hP]; simp
    simpa [d] using h
  have hq : (zeros q).card = 8 := by
    have h : q ∈ Finset.univ.filter fun v => d v = 8 := by rw [hP]; simp
    simpa [d] using h
  obtain ⟨x,hx⟩ := hQuartic
  have hxp : x ≠ p := by intro h; rw [h] at hx; omega
  have hxq : x ≠ q := by intro h; rw [h] at hx; omega
  refine ⟨p,q,x,hpq,hp,hq,hx,hHH p q hpq hp hq, ?_⟩
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hix => ?_⟩
  have hThree : ({p,q,x} : Finset V) ⊆ J i := by
    have hi' := Finset.mem_inter.mp hi
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [J,hi'.1]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [J,hi'.2]
    · have he := Finset.mem_singleton.mp hv
      simp [J,he,hix]
  have he := Finset.card_le_card hThree
  have hc : ({p,q,x} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq,Ne.symm hxp]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hxq]), Finset.card_singleton]
  rw [hc, hRoots i] at he
  omega

end OctonionRank
