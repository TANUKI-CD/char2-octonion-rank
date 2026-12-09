import OctonionRank.LowerBound.PairedQuadricSmoothSS4b

/-! The semisimple twist with nonunit multiplier is impossible: counting the nodes over the
roots of the chart quartic (`smooth_polar_pair_exclusion`, section "Nonunit multiplier and a
nondecomposable leading column"). -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

set_option maxHeartbeats 4000000 in
/-- The semisimple twist with `t t' ≠ 1` is impossible. -/
theorem false_of_diag_nonunit [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' : F)
    (htt : t ≠ t') (h1 : t * t' ≠ 1) (hH : K.H = !![t, 0; 0, t']) : False := by
  classical
  have hdet0 : t * t' ≠ 0 := by
    have := K.hH
    rw [hH, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of] at this
    have h2 := this.ne_zero; simpa using h2
  have ht : t ≠ 0 := left_ne_zero_of_mul hdet0
  have ht' : t' ≠ 0 := right_ne_zero_of_mul hdet0
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (t * t') (by norm_num : 0 < 2)
  have hσ0 : σ ≠ 0 := by rintro rfl; apply hdet0; rw [← hσ]; ring
  have hσ1 : σ ≠ 1 := by rintro rfl; apply h1; rw [← hσ]; ring
  obtain ⟨R1, R2, R3⟩ := K.ss_det_relations hG t t' σ hH hσ hσ0 hσ1 ht htt
  obtain ⟨P, hP0, hPdeg, hProot⟩ := K.ss_quartic hG t t' σ hH hσ hσ0 hσ1 ht htt
  have hE := K.ss_node_eqs hG t t' σ hH hσ hσ0 hσ1 ht
  have hq0 : σ ^ 2 + σ ≠ 0 := by
    have : σ ^ 2 + σ = σ * (σ + 1) := by ring
    rw [this]
    exact mul_ne_zero hσ0 (fun h => hσ1 (by linear_combination (norm := char2_ring) h))
  have htt' : t + t' ≠ 0 := fun h => htt (by linear_combination (norm := char2_ring) h)
  set u := K.N.u with hu
  set z : Fin 10 → F := fun s => K.r' s + σ * K.r s with hz
  set q := σ ^ 2 + σ with hq
  set d00 := K.D (e2 0 0) 0 0
  set d03 := K.D (e2 1 1) 0 0
  set d30 := K.D (e2 0 0) 1 1
  set d33 := K.D (e2 1 1) 1 1
  set x00 := K.D (e2 0 1) 0 0
  set x01 := K.D (e2 1 0) 0 0
  set x10 := K.D (e2 0 1) 1 1
  set x11 := K.D (e2 1 0) 1 1
  set d11 := K.D (e2 0 1) 0 1
  set d12 := K.D (e2 1 0) 0 1
  set d21 := K.D (e2 0 1) 1 0
  set d22 := K.D (e2 1 0) 1 0
  -- the block equations as functions of the parameter
  have E1 : ∀ s, (q * (d00 + z s) + (z s ^ 2 + z s) * (t + σ)) * u s 0 0 + q * d03 * u s 1 1 +
      q * x00 * u s 0 1 + q * x01 * u s 1 0 = 0 := fun s => (hE s).1
  have E2 : ∀ s, q * d30 * u s 0 0 + (q * (d33 + z s) + (z s ^ 2 + z s) * (t' + σ)) * u s 1 1 +
      q * x10 * u s 0 1 + q * x11 * u s 1 0 = 0 := fun s => (hE s).2.1
  have E3 : ∀ s, (q * (d11 + z s) + (z s ^ 2 + z s) * σ) * u s 0 1 +
      (q * d12 + (z s ^ 2 + z s) * t') * u s 1 0 = 0 := fun s => (hE s).2.2.1
  have E4 : ∀ s, (q * d21 + (z s ^ 2 + z s) * t) * u s 0 1 +
      (q * (d22 + z s) + (z s ^ 2 + z s) * σ) * u s 1 0 = 0 := fun s => (hE s).2.2.2
  -- the mixed block never vanishes
  have hMne : ∀ w : F, ((q * (d11 + w) + (w ^ 2 + w) * σ ≠ 0 ∨ q * d12 + (w ^ 2 + w) * t' ≠ 0) ∨
      (q * d21 + (w ^ 2 + w) * t ≠ 0 ∨ q * (d22 + w) + (w ^ 2 + w) * σ ≠ 0)) := by
    intro w
    by_contra hc
    push Not at hc
    obtain ⟨⟨-, h2⟩, h3, -⟩ := hc
    have : q * σ ^ 2 = 0 := by
      rw [← R2]; linear_combination (norm := char2_ring) t * h2 + t' * h3
    exact mul_ne_zero hq0 (pow_ne_zero 2 hσ0) this
  -- fiber bounds
  have fib3 : ∀ w, (univ.filter fun s => z s = w).card ≤ 3 := by
    intro w
    rcases hMne w with h | h
    · exact K.N.card_le_three_mixed _ _ _ h fun s hs => by
        have := E3 s; rw [(mem_filter.mp hs).2] at this; exact this
    · exact K.N.card_le_three_mixed _ _ _ h fun s hs => by
        have := E4 s; rw [(mem_filter.mp hs).2] at this; exact this
  have fib2 : ∀ w, ((q * (d00 + w) + (w ^ 2 + w) * (t + σ) ≠ 0 ∨ q * d03 ≠ 0) ∨
      (q * d30 ≠ 0 ∨ q * (d33 + w) + (w ^ 2 + w) * (t' + σ) ≠ 0)) →
      (univ.filter fun s => z s = w).card ≤ 2 := by
    intro w hP
    have m3 : ∀ s ∈ univ.filter (fun s => z s = w), _ := fun s hs => by
      have e3 := E3 s; rw [(mem_filter.mp hs).2] at e3; exact e3
    have m4 : ∀ s ∈ univ.filter (fun s => z s = w), _ := fun s hs => by
      have e4 := E4 s; rw [(mem_filter.mp hs).2] at e4; exact e4
    have p1 : ∀ s ∈ univ.filter (fun s => z s = w), _ := fun s hs => by
      have e1 := E1 s; rw [(mem_filter.mp hs).2] at e1; exact e1
    have p2 : ∀ s ∈ univ.filter (fun s => z s = w), _ := fun s hs => by
      have e2 := E2 s; rw [(mem_filter.mp hs).2] at e2; exact e2
    rcases hMne w with hm | hm <;> rcases hP with hp | hp
    · exact K.N.card_le_two_mixed_pure _ _ _ _ _ _ _ hm hp m3 p1
    · exact K.N.card_le_two_mixed_pure _ _ _ _ _ _ _ hm hp m3 p2
    · exact K.N.card_le_two_mixed_pure _ _ _ _ _ _ _ hm hp m4 p1
    · exact K.N.card_le_two_mixed_pure _ _ _ _ _ _ _ hm hp m4 p2
  have fib1 : (x00 = 0 ∧ x01 = 0 ∧ x10 = 0 ∧ x11 = 0) → ∀ w,
      ((q * (d00 + w) + (w ^ 2 + w) * (t + σ) ≠ 0 ∨ q * d03 ≠ 0) ∨
        (q * d30 ≠ 0 ∨ q * (d33 + w) + (w ^ 2 + w) * (t' + σ) ≠ 0)) →
      (univ.filter fun s => z s = w).card ≤ 1 := by
    rintro ⟨h00, h01, h10, h11⟩ w hP
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    apply K.N.polar_ne hab
    have za := (mem_filter.mp ha).2
    have zb := (mem_filter.mp hb).2
    have a1 := E1 a; have a2 := E2 a; have a3 := E3 a; have a4 := E4 a
    have b1 := E1 b; have b2 := E2 b; have b3 := E3 b; have b4 := E4 b
    rw [za] at a1 a2 a3 a4
    rw [zb] at b1 b2 b3 b4
    rw [h00, h01] at a1 b1
    rw [h10, h11] at a2 b2
    have wp := wedge_of_ker _ _ _ _ (u a 0 0) (u a 1 1) (u b 0 0) (u b 1 1) hP
      (by linear_combination a1) (by linear_combination a2) (by linear_combination b1)
      (by linear_combination b2)
    have wm := wedge_of_ker _ _ _ _ (u a 0 1) (u a 1 0) (u b 0 1) (u b 1 0) (hMne w) a3 a4 b3 b4
    show u a 0 0 * u b 1 1 + u a 1 1 * u b 0 0 + u a 0 1 * u b 1 0 + u a 1 0 * u b 0 1 = 0
    linear_combination (norm := char2_ring) wp + wm
  have hW0u : ∀ w w', q * (d00 + w) + (w ^ 2 + w) * (t + σ) = 0 →
      q * (d33 + w) + (w ^ 2 + w) * (t' + σ) = 0 →
      q * (d00 + w') + (w' ^ 2 + w') * (t + σ) = 0 →
      q * (d33 + w') + (w' ^ 2 + w') * (t' + σ) = 0 → w = w' := by
    intro w w' a1 a2 b1 b2
    have k : (w ^ 2 + w + (w' ^ 2 + w')) * (t + t') = 0 := by
      linear_combination (norm := char2_ring) a1 + a2 + b1 + b2
    have k' := (mul_eq_zero.mp k).resolve_right htt'
    have : q * (w - w') = 0 := by
      linear_combination (norm := char2_ring) a1 + b1 + (t + σ) * k'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hq0)
  set Z := P.roots.toFinset with hZ
  have hroot : ∀ s, (u s 0 0 ≠ 0 ∨ u s 1 1 ≠ 0) → z s ∈ Z := by
    intro s hs
    rw [hZ, Multiset.mem_toFinset, mem_roots hP0]
    exact hProot s hs
  have hZcard : Z.card ≤ 4 := (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
  -- off-chart nodes
  set OA := univ.filter fun s => u s 0 0 = 0 ∧ u s 1 1 = 0 ∧ u s 1 0 = 0 with hOA
  set OB := univ.filter fun s => u s 0 0 = 0 ∧ u s 1 1 = 0 ∧ u s 0 1 = 0 with hOB
  have hOA1 : OA.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb; by_contra hab; apply K.N.polar_ne hab
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.mp ha
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.mp hb
    show u a 0 0 * u b 1 1 + u a 1 1 * u b 0 0 + u a 0 1 * u b 1 0 + u a 1 0 * u b 0 1 = 0
    rw [a1, a2, a3, b3]; ring
  have hOB1 : OB.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb; by_contra hab; apply K.N.polar_ne hab
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.mp ha
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.mp hb
    show u a 0 0 * u b 1 1 + u a 1 1 * u b 0 0 + u a 0 1 * u b 1 0 + u a 1 0 * u b 0 1 = 0
    rw [a1, a2, a3, b3]; ring
  have hOAx : ∀ o ∈ OA, x00 = 0 ∧ x10 = 0 := by
    intro o ho
    obtain ⟨-, o1, o2, o3⟩ := mem_filter.mp ho
    have hne : u o 0 1 ≠ 0 := by
      intro h; apply K.N.u_ne o; show u o = 0
      ext i j; fin_cases i <;> fin_cases j <;> simp [o1, o2, o3, h]
    have e1 := E1 o; have e2 := E2 o
    rw [o1, o2, o3] at e1 e2
    simp only [mul_zero, zero_add, add_zero] at e1 e2
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hne)).resolve_left hq0,
      (mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hne)).resolve_left hq0⟩
  have hOBx : ∀ o ∈ OB, x01 = 0 ∧ x11 = 0 := by
    intro o ho
    obtain ⟨-, o1, o2, o3⟩ := mem_filter.mp ho
    have hne : u o 1 0 ≠ 0 := by
      intro h; apply K.N.u_ne o; show u o = 0
      ext i j; fin_cases i <;> fin_cases j <;> simp [o1, o2, o3, h]
    have e1 := E1 o; have e2 := E2 o
    rw [o1, o2, o3] at e1 e2
    simp only [mul_zero, zero_add, add_zero] at e1 e2
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hne)).resolve_left hq0,
      (mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hne)).resolve_left hq0⟩
  -- chart and off-chart
  set C := univ.filter fun s => u s 0 0 ≠ 0 ∨ u s 1 1 ≠ 0 with hC
  set O := univ.filter fun s => ¬(u s 0 0 ≠ 0 ∨ u s 1 1 ≠ 0) with hO
  have hCO : C.card + O.card = 10 := by
    rw [hC, hO, Finset.card_filter_add_card_filter_not]; simp
  have hOsub : O ⊆ OA ∪ OB := by
    intro s hs
    have h := (mem_filter.mp hs).2
    push Not at h
    obtain ⟨h0, h1'⟩ := h
    have hd := K.N.det_zero s
    rw [Matrix.det_fin_two] at hd
    change u s 0 0 * u s 1 1 - u s 0 1 * u s 1 0 = 0 at hd
    rw [h0, h1', zero_mul, zero_sub, neg_eq_zero] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h0, h1', h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0, h1', h⟩)
  have hCsum : C.card = ∑ w ∈ Z, (C.filter fun s => z s = w).card :=
    card_eq_sum_card_fiberwise (fun s hs => hroot s (mem_filter.mp hs).2)
  have hfibC : ∀ w, (C.filter fun s => z s = w).card ≤ (univ.filter fun s => z s = w).card :=
    fun w => card_le_card (fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩)
  set pz : F → Prop := fun w => q * (d00 + w) + (w ^ 2 + w) * (t + σ) = 0 ∧ q * d03 = 0 ∧
    q * d30 = 0 ∧ q * (d33 + w) + (w ^ 2 + w) * (t' + σ) = 0 with hpz
  set W0 := Z.filter pz with hW0
  set Wr := Z.filter fun w => ¬ pz w with hWr
  have hW0card : W0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨-, a1, -, -, a2⟩ := mem_filter.mp ha
    obtain ⟨-, b1, -, -, b2⟩ := mem_filter.mp hb
    exact hW0u a b a1 a2 b1 b2
  have hsplit := Finset.sum_filter_add_sum_filter_not Z pz
    (fun w => (C.filter fun s => z s = w).card)
  have hZsplit : W0.card + Wr.card = Z.card := Finset.card_filter_add_card_filter_not (s := Z) pz
  have hPt : ∀ w ∈ Wr,
      ((q * (d00 + w) + (w ^ 2 + w) * (t + σ) ≠ 0 ∨ q * d03 ≠ 0) ∨
        (q * d30 ≠ 0 ∨ q * (d33 + w) + (w ^ 2 + w) * (t' + σ) ≠ 0)) := by
    intro w hw
    have h := (mem_filter.mp hw).2
    by_contra hc; push Not at hc; exact h ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩
  have hW0bound : ∑ w ∈ W0, (C.filter fun s => z s = w).card ≤ W0.card * 3 := by
    have := Finset.sum_le_card_nsmul W0 (fun w => (C.filter fun s => z s = w).card) 3
      (fun w _ => (hfibC w).trans (fib3 w))
    simpa [smul_eq_mul] using this
  by_cases hX : x00 = 0 ∧ x01 = 0 ∧ x10 = 0 ∧ x11 = 0
  · have hrest : ∑ w ∈ Wr, (C.filter fun s => z s = w).card ≤ Wr.card * 1 := by
      have := Finset.sum_le_card_nsmul Wr (fun w => (C.filter fun s => z s = w).card) 1
        (fun w hw => (hfibC w).trans (fib1 hX w (hPt w hw)))
      simpa [smul_eq_mul] using this
    have hOc : O.card ≤ 2 := (card_le_card hOsub).trans ((card_union_le _ _).trans (by omega))
    have hCle : C.card ≤ W0.card * 3 + Wr.card * 1 := by
      rw [hCsum, ← hsplit]; exact add_le_add hW0bound hrest
    omega
  · have hrest : ∑ w ∈ Wr, (C.filter fun s => z s = w).card ≤ Wr.card * 2 := by
      have := Finset.sum_le_card_nsmul Wr (fun w => (C.filter fun s => z s = w).card) 2
        (fun w hw => (hfibC w).trans (fib2 w (hPt w hw)))
      simpa [smul_eq_mul] using this
    have hOc : O.card ≤ 1 := by
      by_cases hA : OA = ∅
      · rw [hA, empty_union] at hOsub; exact (card_le_card hOsub).trans hOB1
      by_cases hB : OB = ∅
      · rw [hB, union_empty] at hOsub; exact (card_le_card hOsub).trans hOA1
      exfalso
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      exact hX ⟨(hOAx a ha).1, (hOBx b hb).1, (hOAx a ha).2, (hOBx b hb).2⟩
    have hCle : C.card ≤ W0.card * 3 + Wr.card * 2 := by
      rw [hCsum, ← hsplit]; exact add_le_add hW0bound hrest
    by_cases hO0 : O.card = 0
    · omega
    · -- one off-chart node: the special root carries at most two chart nodes
      obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
      have hoC : o ∉ C := by
        intro h; exact (mem_filter.mp ho).2 (mem_filter.mp h).2
      have hW0two : ∀ w ∈ W0, (C.filter fun s => z s = w).card ≤ 2 := by
        intro w hw
        obtain ⟨-, w1, w2, w3, w4⟩ := mem_filter.mp hw
        rcases mem_union.mp (hOsub ho) with hoA | hoB
        · obtain ⟨hx00, hx10⟩ := hOAx o hoA
          have hx : x01 ≠ 0 ∨ x11 ≠ 0 := by
            by_contra hc; push Not at hc; exact hX ⟨hx00, hc.1, hx10, hc.2⟩
          have hsub : insert o (C.filter fun s => z s = w) ⊆
              univ.filter fun s => (0 : F) * u s 0 1 + 1 * u s 1 0 = 0 := by
            intro s hs
            rcases mem_insert.mp hs with rfl | hs
            · simp [(mem_filter.mp hoA).2.2.2]
            · have zs := (mem_filter.mp hs).2
              have e1 := E1 s; have e2 := E2 s
              rw [zs, w1, w2, hx00] at e1
              rw [zs, w3, w4, hx10] at e2
              simp only [zero_mul, mul_zero, zero_add] at e1 e2
              have : u s 1 0 = 0 := by
                rcases hx with h | h
                · exact (mul_eq_zero.mp e1).resolve_left (mul_ne_zero hq0 h)
                · exact (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hq0 h)
              simp [this]
          have h4 := card_le_card hsub
          have h5 := K.N.card_le_three_mixed (univ.filter fun s => (0 : F) * u s 0 1 + 1 * u s 1 0 = 0)
            0 1 (Or.inr one_ne_zero) (fun s hs => (mem_filter.mp hs).2)
          rw [card_insert_of_notMem (fun h => hoC (mem_filter.mp h).1)] at h4
          omega
        · obtain ⟨hx01, hx11⟩ := hOBx o hoB
          have hx : x00 ≠ 0 ∨ x10 ≠ 0 := by
            by_contra hc; push Not at hc; exact hX ⟨hc.1, hx01, hc.2, hx11⟩
          have hsub : insert o (C.filter fun s => z s = w) ⊆
              univ.filter fun s => (1 : F) * u s 0 1 + 0 * u s 1 0 = 0 := by
            intro s hs
            rcases mem_insert.mp hs with rfl | hs
            · simp [(mem_filter.mp hoB).2.2.2]
            · have zs := (mem_filter.mp hs).2
              have e1 := E1 s; have e2 := E2 s
              rw [zs, w1, w2, hx01] at e1
              rw [zs, w3, w4, hx11] at e2
              simp only [zero_mul, mul_zero, zero_add, add_zero] at e1 e2
              have : u s 0 1 = 0 := by
                rcases hx with h | h
                · exact (mul_eq_zero.mp e1).resolve_left (mul_ne_zero hq0 h)
                · exact (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hq0 h)
              simp [this]
          have h4 := card_le_card hsub
          have h5 := K.N.card_le_three_mixed (univ.filter fun s => (1 : F) * u s 0 1 + 0 * u s 1 0 = 0)
            1 0 (Or.inl one_ne_zero) (fun s hs => (mem_filter.mp hs).2)
          rw [card_insert_of_notMem (fun h => hoC (mem_filter.mp h).1)] at h4
          omega
      have hW0b2 : ∑ w ∈ W0, (C.filter fun s => z s = w).card ≤ W0.card * 2 := by
        have := Finset.sum_le_card_nsmul W0 (fun w => (C.filter fun s => z s = w).card) 2 hW0two
        simpa [smul_eq_mul] using this
      have hCle2 : C.card ≤ W0.card * 2 + Wr.card * 2 := by
        rw [hCsum, ← hsplit]; exact add_le_add hW0b2 hrest
      omega

end SmoothPairCore

end OctonionRank
