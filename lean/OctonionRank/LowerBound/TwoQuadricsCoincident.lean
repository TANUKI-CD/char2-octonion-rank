import OctonionRank.LowerBound.TwoQuadricsFrobenius

/-! The coincident-scroll exclusion in abstract form.  Ten vectors `rₜ`, every four independent
(no nonzero covector kills four of them).  Four covectors `x₀, x₁, x₂, x₃` form a basis; the plus
diagonal roots are `(x₀, x₁, x₂)`, the minus ones `(x₀, x₁, x₃)`.  The plus polar roots are
`(l₀, l₁, l₂)` and the minus ones `(l₀, l₁, l₃)` (coincident first two polar roots), with `l₀, l₁`
independent.  At every label the polar squares are proportional to the diagonal roots on each side
(`ℓ(rₜ)^[2] ∧ g(rₜ) = 0`).  This is impossible: outside at most four labels both sides combine to
`M rₜ = κₜ (N rₜ)^[2]` with `κₜ ≠ 0`, contradicting `frobenius_fixed_six`. -/

namespace OctonionRank

open Matrix

variable {F : Type*} [Field F]

/-- `m` independent covectors kill at most `4 - m` vectors among ten in general position. -/
theorem kill_card {m : ℕ} (hm : 1 ≤ m) (hm4 : m ≤ 4) (r : Fin 10 → Vec 4 F)
    (hgen : ∀ l : Vec 4 F, l ≠ 0 → ∀ S : Finset (Fin 10), S.card = 4 →
      (∀ t ∈ S, dot l (r t) = 0) → False)
    (u : Fin m → Vec 4 F) (hu : LinearIndependent F u) (Z : Finset (Fin 10))
    (hZ : ∀ t ∈ Z, ∀ i, dot (u i) (r t) = 0) : Z.card ≤ 4 - m := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSZ, hS⟩ := Finset.exists_subset_card_eq (show 5 - m ≤ Z.card by omega)
  have hc : m - 1 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
    omega
  obtain ⟨T', hT'S, hT'⟩ := Finset.exists_subset_card_eq hc
  let e := T'.orderEmbOfFin hT'
  let A : Matrix (Fin m) (Fin m) F := fun j i =>
    if h : j.val < m - 1 then dot (u i) (r (e ⟨j.val, h⟩)) else 0
  have hA : A.det = 0 := by
    apply det_eq_zero_of_row_eq_zero ⟨m - 1, by omega⟩
    intro i
    simp [A]
  obtain ⟨c, hc0, hcA⟩ := exists_mulVec_eq_zero_iff.mpr hA
  set l : Vec 4 F := ∑ i, c i • u i with hl
  have hdot : ∀ t, dot l (r t) = ∑ i, c i * dot (u i) (r t) := by
    intro t
    simp only [hl, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hl0 : l ≠ 0 := by
    intro h0
    exact hc0 (funext fun i => Fintype.linearIndependent_iff.mp hu c h0.symm.symm i)
  apply hgen l hl0 (S ∪ T') (by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun t ht ht' =>
      (Finset.mem_sdiff.mp (hT'S ht')).2 ht), hS, hT']
    omega)
  intro t ht
  rw [hdot]
  rcases Finset.mem_union.mp ht with ht | ht
  · exact Finset.sum_eq_zero fun i _ => by rw [hZ t (hSZ ht) i, mul_zero]
  · have hmem : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ht
    obtain ⟨j, rfl⟩ := hmem
    have hj : j.val < m - 1 := by have := j.2; omega
    have := congrFun hcA ⟨j.val, by omega⟩
    simp only [mulVec, dotProduct, A, dif_pos hj, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

variable [CharP F 2]

omit [CharP F 2] in
/-- Proportionality of a polar-square triple and a diagonal triple gives a nonzero scalar. -/
theorem triple_scalar {L G : Fin 3 → F} (hprop : ∀ i j, L i ^ 2 * G j = L j ^ 2 * G i)
    (hG : G ≠ 0) {k : Fin 3} (hk : L k ≠ 0) :
    G k ≠ 0 ∧ ∀ j, G j = (G k / L k ^ 2) * L j ^ 2 := by
  have hk2 : L k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hj : ∀ j, G j = (G k / L k ^ 2) * L j ^ 2 := by
    intro j
    field_simp
    linear_combination hprop k j
  refine ⟨fun h0 => hG (funext fun j => by rw [hj j, h0]; simp), hj⟩

/-- The coincident-scroll configuration is impossible (indexed form). -/
theorem coincident_scroll_core (r : Fin 10 → Vec 4 F)
    (hgen : ∀ l : Vec 4 F, l ≠ 0 → ∀ S : Finset (Fin 10), S.card = 4 →
      (∀ t ∈ S, dot l (r t) = 0) → False)
    (x l : Fin 4 → Vec 4 F) (hx : (Matrix.of x).det ≠ 0)
    (hl : LinearIndependent F ![l 0, l 1])
    (hplus : ∀ t (i j : Fin 3), dot (l (![0, 1, 2] i)) (r t) ^ 2 * dot (x (![0, 1, 2] j)) (r t) =
      dot (l (![0, 1, 2] j)) (r t) ^ 2 * dot (x (![0, 1, 2] i)) (r t))
    (hminus : ∀ t (i j : Fin 3), dot (l (![0, 1, 3] i)) (r t) ^ 2 * dot (x (![0, 1, 3] j)) (r t) =
      dot (l (![0, 1, 3] j)) (r t) ^ 2 * dot (x (![0, 1, 3] i)) (r t)) :
    False := by
  classical
  have hxind : LinearIndependent F x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := vecMul_cancel (B := Matrix.of x) hx (x := c) (y := 0) (by
      rw [vecMul_of_eq_sum, hc, zero_vecMul])
    exact congrFun h
  have hsub : ∀ e : Fin 3 → Fin 4, Function.Injective e → LinearIndependent F (x ∘ e) :=
    fun e he => hxind.comp e he
  -- bad labels
  let Bp := Finset.univ.filter fun t => ∀ i : Fin 3, dot (x (![0, 1, 2] i)) (r t) = 0
  let Bm := Finset.univ.filter fun t => ∀ i : Fin 3, dot (x (![0, 1, 3] i)) (r t) = 0
  let Bl := Finset.univ.filter fun t => ∀ i : Fin 2, dot (![l 0, l 1] i) (r t) = 0
  have hBp : Bp.card ≤ 1 := kill_card (m := 3) (by norm_num) (by norm_num) r hgen _
    (hsub _ (by decide)) Bp fun t ht i => (Finset.mem_filter.mp ht).2 i
  have hBm : Bm.card ≤ 1 := kill_card (m := 3) (by norm_num) (by norm_num) r hgen _
    (hsub _ (by decide)) Bm fun t ht i => (Finset.mem_filter.mp ht).2 i
  have hBl : Bl.card ≤ 2 := kill_card (m := 2) (by norm_num) (by norm_num) r hgen _ hl Bl
    fun t ht i => (Finset.mem_filter.mp ht).2 i
  let Good := Finset.univ \ (Bp ∪ Bm ∪ Bl)
  have hGood : 6 ≤ Good.card := by
    have h1 := Finset.card_union_le (Bp ∪ Bm) Bl
    have h2 := Finset.card_union_le Bp Bm
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- the Frobenius relation on good labels
  have hrel : ∀ t ∈ Good, ∃ κ : F, κ ≠ 0 ∧
      Matrix.of x *ᵥ r t = κ • sqVec (Matrix.of l *ᵥ r t) := by
    intro t ht
    have ht' := (Finset.mem_sdiff.mp ht).2
    simp only [Finset.mem_union, not_or] at ht'
    obtain ⟨⟨hp, hm⟩, hb⟩ := ht'
    simp only [Bp, Bm, Bl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hp hm hb
    obtain ⟨k, hk⟩ := hb
    have hk' : dot (l (![0, 1, 2] (Fin.castSucc k))) (r t) ≠ 0 := by
      fin_cases k <;> simpa using hk
    have hkm : dot (l (![0, 1, 3] (Fin.castSucc k))) (r t) ≠ 0 := by
      fin_cases k <;> simpa using hk
    have hGp : (fun j : Fin 3 => dot (x (![0, 1, 2] j)) (r t)) ≠ 0 := by
      obtain ⟨i, hi⟩ := hp; exact fun h => hi (congrFun h i)
    have hGm : (fun j : Fin 3 => dot (x (![0, 1, 3] j)) (r t)) ≠ 0 := by
      obtain ⟨i, hi⟩ := hm; exact fun h => hi (congrFun h i)
    obtain ⟨hne, hP⟩ := triple_scalar (L := fun j => dot (l (![0, 1, 2] j)) (r t))
      (G := fun j => dot (x (![0, 1, 2] j)) (r t)) (hplus t) hGp hk'
    obtain ⟨-, hMm⟩ := triple_scalar (L := fun j => dot (l (![0, 1, 3] j)) (r t))
      (G := fun j => dot (x (![0, 1, 3] j)) (r t)) (hminus t) hGm hkm
    have hsame : ∀ j : Fin 3, ![0, 1, 2] (Fin.castSucc k) = (![0, 1, 3] (Fin.castSucc k) : Fin 4) := by
      intro _; fin_cases k <;> rfl
    rw [← hsame 0] at hMm
    refine ⟨_, div_ne_zero hne (pow_ne_zero 2 hk'), ?_⟩
    funext q
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, sqVec]
    have hd : ∀ v w : Vec 4 F, (∑ j, v j * w j) = dot v w := fun _ _ => rfl
    rw [hd, hd]
    fin_cases q
    · exact hP 0
    · exact hP 1
    · exact hP 2
    · exact hMm 2
  -- six good labels
  obtain ⟨G6, hG6, hG6c⟩ := Finset.exists_subset_card_eq hGood
  let g := G6.orderEmbOfFin hG6c
  have hgG : ∀ i, g i ∈ Good := fun i => hG6 (Finset.orderEmbOfFin_mem G6 hG6c i)
  choose κ hκ hκrel using fun i => hrel (g i) (hgG i)
  apply frobenius_fixed_six hx (fun i => r (g i)) κ hκ hκrel
  intro f hf hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  apply hgen v hv0 (Finset.univ.map ⟨g ∘ f, g.injective.comp hf⟩) (by simp)
  intro t ht
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ht
  have := congrFun hv i
  simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
  rw [← this, dot]
  exact Finset.sum_congr rfl fun _ _ => by simp [Function.comp]; ring

omit [CharP F 2] in
/-- Three pairwise relations give the full proportionality of two triples. -/
theorem triple_of_pairs {L G : Fin 3 → F} (h01 : L 0 ^ 2 * G 1 = L 1 ^ 2 * G 0)
    (h02 : L 0 ^ 2 * G 2 = L 2 ^ 2 * G 0) (h12 : L 1 ^ 2 * G 2 = L 2 ^ 2 * G 1) :
    ∀ i j, L i ^ 2 * G j = L j ^ 2 * G i := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

omit [CharP F 2] in
theorem dot_smul_left' (c : F) (u v : Vec 4 F) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The coincident-scroll configuration is impossible: plus diagonal roots `(x_A, x_B, x₃)` and polar
roots `(l_A, l_B, l₃)`, minus diagonal roots `(x_A, x_B, y₃)` and polar roots `(c l_A, c l_B, m₃)`, with
the split (proportionality) relations at all ten labels. -/
theorem coincident_scroll_false (r : Fin 10 → Vec 4 F)
    (four : ∀ (c : Vec 4 F) (S : Finset (Fin 10)), S.card = 4 → (∀ t ∈ S, dot c (r t) = 0) → c = 0)
    (xA xB x3 y3 lA lB l3 m3 : Vec 4 F) (c : F) (hc : c ≠ 0)
    (hM : LinearIndependent F ![xA, xB, x3, y3])
    (hl : LinearIndependent F ![lA, lB, l3])
    (p1 : ∀ t, dot xA (r t) * dot lB (r t) ^ 2 = dot xB (r t) * dot lA (r t) ^ 2)
    (p2 : ∀ t, dot xA (r t) * dot l3 (r t) ^ 2 = dot x3 (r t) * dot lA (r t) ^ 2)
    (p3 : ∀ t, dot xB (r t) * dot l3 (r t) ^ 2 = dot x3 (r t) * dot lB (r t) ^ 2)
    (m1 : ∀ t, dot xA (r t) * dot m3 (r t) ^ 2 = dot y3 (r t) * (c * dot lA (r t)) ^ 2)
    (m2 : ∀ t, dot xB (r t) * dot m3 (r t) ^ 2 = dot y3 (r t) * (c * dot lB (r t)) ^ 2) :
    False := by
  have hgen : ∀ l : Vec 4 F, l ≠ 0 → ∀ S : Finset (Fin 10), S.card = 4 →
      (∀ t ∈ S, dot l (r t) = 0) → False := fun l hl0 S hS hz => hl0 (four l S hS hz)
  have hx : (Matrix.of ![xA, xB, x3, y3]).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.mpr h0
    rw [vecMul_of_eq_sum] at hv
    exact hv0 (funext fun i => Fintype.linearIndependent_iff.mp hM v hv i)
  have hl2 : LinearIndependent F ![lA, lB] := by
    have h := hl.comp ![0, 1] (by decide)
    convert h using 1
    funext i; fin_cases i <;> rfl
  have hcm : ∀ t, dot (c⁻¹ • m3) (r t) = c⁻¹ * dot m3 (r t) := fun t => dot_smul_left' _ _ _
  refine coincident_scroll_core r hgen ![xA, xB, x3, y3] ![lA, lB, l3, c⁻¹ • m3] hx hl2
    (fun t => triple_of_pairs ?_ ?_ ?_) (fun t => triple_of_pairs ?_ ?_ ?_)
  · simp only [Matrix.cons_val]; linear_combination -(p1 t)
  · simp only [Matrix.cons_val]; linear_combination -(p2 t)
  · simp only [Matrix.cons_val]; linear_combination -(p3 t)
  · simp only [Matrix.cons_val]; linear_combination -(p1 t)
  · simp only [Matrix.cons_val]
    rw [hcm]
    have h := m1 t
    field_simp
    linear_combination -h
  · simp only [Matrix.cons_val]
    rw [hcm]
    have h := m2 t
    field_simp
    linear_combination -h

end OctonionRank
