import OctonionRank.LowerBound.RootCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace OctonionRank

open scoped BigOperators

theorem smooth_root_graph_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (m : V → V → ℕ)
    (hm : ∀ v w, m v w = m w v) (hloop : ∀ v, m v v = 0)
    (d : V → ℕ) (hdeg : ∀ v, d v = ∑ w, m v w)
    (hTotal : ∑ v, d v = 24)
    (hDegrees : ∀ v, d v = 2 ∨ d v = 3 ∨ d v = 4 ∨ d v = 8)
    (hQuartic : ∃ v, d v = 4)
    (hTwo : ∀ v w, d v = 2 → d w = 4 → 1 ≤ m v w)
    (hThree : ∀ v w, d v = 3 → d w = 4 → 2 ≤ m v w)
    (hQQ : ∀ v w, d v = 4 → d w = 4 → m v w = 0 ∨ m v w = 3)
    (hHH : ∀ v w, v ≠ w → d v = 8 → d w = 8 → m v w = 4) :
    (Finset.univ.filter fun v => d v = 2).card = 0 ∧
    (Finset.univ.filter fun v => d v = 3).card = 0 ∧
    (Finset.univ.filter fun v => d v = 4).card = 2 ∧
    (Finset.univ.filter fun v => d v = 8).card = 2 := by
  let A := Finset.univ.filter fun v => d v = 2
  let B := Finset.univ.filter fun v => d v = 3
  let Q := Finset.univ.filter fun v => d v = 4
  let H := Finset.univ.filter fun v => d v = 8
  have hA (v : V) : v ∈ A ↔ d v = 2 := by simp [A]
  have hB (v : V) : v ∈ B ↔ d v = 3 := by simp [B]
  have hQ (v : V) : v ∈ Q ↔ d v = 4 := by simp [Q]
  have hH (v : V) : v ∈ H ↔ d v = 8 := by simp [H]
  obtain ⟨q₀, hq₀⟩ := hQuartic
  have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q₀, (hQ _).mpr hq₀⟩
  have hDegSum : 2 * A.card + 3 * B.card + 4 * Q.card + 8 * H.card = 24 := by
    have hexpand : ∑ v, d v =
        ∑ v, ((if d v = 2 then 2 else 0) + (if d v = 3 then 3 else 0) +
          (if d v = 4 then 4 else 0) + (if d v = 8 then 8 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases hDegrees v with h | h | h | h <;> simp [h]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hexpand
    simpa [A, B, Q, H, hTotal, mul_comm] using hexpand.symm
  have hMono (K L : Finset V) (hKL : K ⊆ L) (f : V → ℕ) :
      (∑ v ∈ K, f v) ≤ ∑ v ∈ L, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg hKL (fun _ _ _ => Nat.zero_le _)
  have hLower (v : V) (K : Finset V) (k : ℕ) (h : ∀ w ∈ K, k ≤ m v w) :
      k * K.card ≤ d v := by
    calc
      k * K.card = ∑ _w ∈ K, k := by simp [mul_comm]
      _ ≤ ∑ w ∈ K, m v w := Finset.sum_le_sum h
      _ ≤ d v := by rw [hdeg]; exact hMono K Finset.univ (Finset.subset_univ _) (m v)
  have hZeroOutside (v a : V) (K : Finset V) (k : ℕ) (ha : a ∉ K)
      (h : ∀ w ∈ K, k ≤ m v w) (hFull : k * K.card = d v) : m v a = 0 := by
    have hk : k * K.card ≤ ∑ w ∈ K, m v w := by
      simpa [mul_comm] using (Finset.sum_le_sum h : (∑ _w ∈ K, k) ≤ ∑ w ∈ K, m v w)
    have hl := hMono (insert a K) Finset.univ (Finset.subset_univ _) (m v)
    rw [Finset.sum_insert ha, ← hdeg] at hl
    omega
  have hQrow (v : V) (hv : v ∈ Q) :
      ∃ n : ℕ, (∑ w ∈ Q, m v w) = 3 * n := by
    let f (w : V) : ℕ := if m v w = 0 then 0 else 1
    refine ⟨∑ w ∈ Q, f w, ?_⟩
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rcases hQQ v w ((hQ v).mp hv) ((hQ w).mp hw) with h | h <;> simp [f,h]
  have hQintern : ∃ n : ℕ, (∑ v ∈ Q, ∑ w ∈ Q, m v w) = 3 * n := by
    let f (v : V) (w : V) : ℕ := if m v w = 0 then 0 else 1
    refine ⟨∑ v ∈ Q, ∑ w ∈ Q, f v w, ?_⟩
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rcases hQQ v w ((hQ v).mp hv) ((hQ w).mp hw) with h | h <;> simp [f,h]
  apply smoothRootCounts A.card B.card Q.card H.card hDegSum hQpos
  · intro _
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v ha hb => by
      have ha' := (hA v).mp ha
      have hb' := (hB v).mp hb
      omega
    have hA₀ : (∑ v ∈ A, 1) ≤ ∑ v ∈ A, m q₀ v := by
      apply Finset.sum_le_sum
      intro v hv
      rw [hm q₀ v]
      exact hTwo v q₀ ((hA v).mp hv) hq₀
    have hB₀ : (∑ v ∈ B, 2) ≤ ∑ v ∈ B, m q₀ v := by
      apply Finset.sum_le_sum
      intro v hv
      rw [hm q₀ v]
      exact hThree v q₀ ((hB v).mp hv) hq₀
    have hCross := hMono (A ∪ B) Finset.univ (Finset.subset_univ _) (m q₀)
    rw [Finset.sum_union hAB, ← hdeg, hq₀] at hCross
    simp [mul_comm] at hA₀ hB₀
    omega
  · intro hTwoQ
    have hBzero : B.card = 0 := by
      by_contra! hc
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      have hh := hLower b Q 2 (fun w hw => hThree b w ((hB b).mp hb) ((hQ w).mp hw))
      rw [(hB b).mp hb] at hh
      omega
    have hAmax : A.card ≤ 4 := by
      have hh := hLower q₀ A 1 (fun a ha => by rw [hm]; exact hTwo a q₀ ((hA a).mp ha) hq₀)
      rw [hq₀] at hh
      omega
    exact ⟨hBzero,hAmax⟩
  · intro hMany
    constructor
    · by_contra! hc
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      have hh := hLower a Q 1 (fun w hw => hTwo a w ((hA a).mp ha) ((hQ w).mp hw))
      rw [(hA a).mp ha] at hh
      omega
    · by_contra! hc
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      have hh := hLower b Q 2 (fun w hw => hThree b w ((hB b).mp hb) ((hQ w).mp hw))
      rw [(hB b).mp hb] at hh
      omega
  · intro hh ha hb
    have hAll (v : V) : v ∈ Q := by
      rcases hDegrees v with hv | hv | hv | hv
      · exact False.elim (by have := Finset.card_pos.mpr ⟨v,(hA v).mpr hv⟩; omega)
      · exact False.elim (by have := Finset.card_pos.mpr ⟨v,(hB v).mpr hv⟩; omega)
      · exact (hQ v).mpr hv
      · exact False.elim (by have := Finset.card_pos.mpr ⟨v,(hH v).mpr hv⟩; omega)
    have hUniv : Q = Finset.univ := Finset.eq_univ_of_forall hAll
    obtain ⟨n,hn⟩ := hQrow q₀ ((hQ _).mpr hq₀)
    rw [hUniv, ← hdeg, hq₀] at hn
    omega
  · intro hHone hQtwo hAfour hBzero
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    have hp8 := (hH p).mp hp
    have hpA : p ∉ A := fun h => by have := (hA p).mp h; omega
    have hpQ : p ∉ Q := fun h => by have := (hQ p).mp h; omega
    have hSole : H = {p} := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hp) (by simp [hHone])
      |>.symm
    have hz (v : V) : m p v = 0 := by
      rcases hDegrees v with hv | hv | hv | hv
      · rw [hm p v]
        exact hZeroOutside v p Q 1 hpQ (fun w hw => hTwo v w hv ((hQ w).mp hw))
          (by rw [hQtwo,hv])
      · have hh := Finset.card_pos.mpr ⟨v,(hB v).mpr hv⟩
        omega
      · rw [hm p v]
        exact hZeroOutside v p A 1 hpA
          (fun w hw => by rw [hm]; exact hTwo w v ((hA w).mp hw) hv)
          (by rw [hAfour,hv])
      · have hh := (hH v).mpr hv
        rw [hSole, Finset.mem_singleton] at hh
        rw [hh, hloop]
    have hd := hdeg p
    simp [hz,hp8] at hd
  · intro hHone hQfour
    have hAB : A.card = 0 ∧ B.card = 0 := by omega
    obtain ⟨p,hSingle⟩ := Finset.card_eq_one.mp hHone
    have hp : d p = 8 := (hH p).mp (by simp [hSingle])
    have hPart : Finset.univ \ H = Q := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hH, hQ]
      constructor
      · intro hn
        rcases hDegrees v with hv | hv | hv | hv
        · exact False.elim (by have := Finset.card_pos.mpr ⟨v,(hA v).mpr hv⟩; omega)
        · exact False.elim (by have := Finset.card_pos.mpr ⟨v,(hB v).mpr hv⟩; omega)
        · exact hv
        · exact False.elim (hn hv)
      · omega
    have hSplit (v : V) : (∑ w ∈ Q, m v w) + m v p = d v := by
      have h := Finset.sum_sdiff (Finset.subset_univ H) (f := m v)
      rwa [hPart, hSingle, Finset.sum_singleton, ← hdeg] at h
    have hpQ : (∑ w ∈ Q, m p w) = 8 := by simpa [hloop,hp] using hSplit p
    have hqSum : (∑ v ∈ Q, d v) = 16 := by
      have he : (∑ v ∈ Q, d v) = ∑ _v ∈ Q, 4 :=
        Finset.sum_congr rfl fun v hv => (hQ v).mp hv
      rw [he]
      simp [hQfour]
    have hCross : (∑ v ∈ Q, m v p) = 8 := by simpa only [hm p] using hpQ
    have hSplitSum : (∑ v ∈ Q, ∑ w ∈ Q, m v w) + (∑ v ∈ Q, m v p) = 16 := by
      rw [← Finset.sum_add_distrib, ← hqSum]
      exact Finset.sum_congr rfl fun v _ => hSplit v
    obtain ⟨n,hn⟩ := hQintern
    omega
  · intro hHtwo
    obtain ⟨p,q,hpq,hPair⟩ := Finset.card_eq_two.mp hHtwo
    have hp : d p = 8 := (hH p).mp (by simp [hPair])
    have hq : d q = 8 := (hH q).mp (by simp [hPair])
    let L := Finset.univ \ H
    have hSplit (v : V) : (∑ w ∈ L, m v w) + (m v p + m v q) = d v := by
      have h := Finset.sum_sdiff (Finset.subset_univ H) (f := m v)
      change (∑ w ∈ L, m v w) + (∑ w ∈ H, m v w) = _ at h
      rwa [hPair, Finset.sum_insert (by simpa using hpq), Finset.sum_singleton, ← hdeg] at h
    have hLSum : ∑ v ∈ L, d v = 8 := by
      have h := Finset.sum_sdiff (Finset.subset_univ H) (f := d)
      change (∑ v ∈ L, d v) + (∑ v ∈ H, d v) = _ at h
      rw [hPair, Finset.sum_insert (by simpa using hpq), Finset.sum_singleton, hp,hq,hTotal] at h
      omega
    have hpL : (∑ v ∈ L, m v p) = 4 := by
      have h := hSplit p
      rw [hloop, hHH p q hpq hp hq, hp] at h
      simp only [hm p] at h
      omega
    have hqL : (∑ v ∈ L, m v q) = 4 := by
      have h := hSplit q
      rw [hloop, hHH q p hpq.symm hq hp, hq] at h
      simp only [hm q] at h
      omega
    have hLL : (∑ v ∈ L, ∑ w ∈ L, m v w) = 0 := by
      have he : (∑ v ∈ L, ((∑ w ∈ L, m v w) + (m v p + m v q))) = 8 :=
        (Finset.sum_congr rfl (fun v _ => hSplit v)).trans hLSum
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at he
      omega
    have hL (v : V) (hv : d v ≠ 8) : v ∈ L := by simp [L,hH,hv]
    have hNoEdge (v w : V) (hv : v ∈ L) (hw : w ∈ L) : m v w = 0 := by
      have h₁ := Finset.single_le_sum (fun i _ => Nat.zero_le (m v i)) hw
      have h₂ := Finset.single_le_sum (fun i _ => Nat.zero_le (∑ j ∈ L, m i j)) hv
      omega
    have hQ₀ := hL q₀ (by omega)
    constructor
    · by_contra! hn
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      have ha2 := (hA a).mp ha
      have h := hNoEdge a q₀ (hL a (by omega)) hQ₀
      have hh := hTwo a q₀ ha2 hq₀
      omega
    · by_contra! hn
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      have hb3 := (hB b).mp hb
      have h := hNoEdge b q₀ (hL b (by omega)) hQ₀
      have hh := hThree b q₀ hb3 hq₀
      omega

end OctonionRank
