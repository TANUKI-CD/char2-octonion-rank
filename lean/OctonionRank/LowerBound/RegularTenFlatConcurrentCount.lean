import OctonionRank.LowerBound.RegularTenFlatConcurrentHigh

/-! The invertible full-rank concurrent case: every label is a fixed vector of a
Frobenius-twisted map up to scale, so at most seven projective directions occur among
the first-row vectors. Two disjoint pairs of labels with equal directions put four polar
parts in a plane of bivectors, contrary to the four-label rule. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The nonzero binary vectors of `F³`. -/
noncomputable def binaryNonzero (F : Type*) [Field F] [DecidableEq F] : Finset (Fin 3 → F) :=
  (Finset.univ.image fun β : Fin 3 → Bool => fun k : Fin 3 => if β k then (1 : F) else 0).erase 0

theorem binaryNonzero_card [DecidableEq F] : (binaryNonzero F).card ≤ 7 := by
  have hmem : (0 : Fin 3 → F) ∈ (Finset.univ.image fun β : Fin 3 → Bool =>
      fun k : Fin 3 => if β k then (1 : F) else 0) :=
    Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, by funext k; simp⟩
  have h8 : (Finset.univ.image fun β : Fin 3 → Bool =>
      fun k : Fin 3 => if β k then (1 : F) else 0).card ≤ 8 :=
    Finset.card_image_le.trans (by simp)
  rw [binaryNonzero, Finset.card_erase_of_mem hmem]
  omega

theorem mem_binaryNonzero [DecidableEq F] {c : Fin 3 → F} (hc : ∀ k, c k = 0 ∨ c k = 1)
    (hc0 : c ≠ 0) : c ∈ binaryNonzero F := by
  refine Finset.mem_erase.mpr ⟨hc0, Finset.mem_image.mpr ⟨fun k => decide (c k = 1),
    Finset.mem_univ _, ?_⟩⟩
  funext k
  rcases hc k with h | h
  · simp [h]
  · simp [h]

namespace RegularSide

variable (s : RegularSide F)

theorem conc_invertible_false [CharP F 2] [IsAlgClosed F] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (hpol : ∀ t, polarPart (s.dyad t) = firstRowAlt (s.concLine t))
    (h3 : finrank F s.polarSpan = 3)
    (G : Matrix (Fin 3) (Fin 3) F) (hG : ∀ t, G.mulVec (s.concLine t) = s.concDiag t)
    (hdet : G.det ≠ 0) : False := by
  classical
  have hℓ (t : Fin 10) : s.concLine t ≠ 0 := by
    intro h0
    apply s.polarPart_ne_zero_of_three hrel hx hy h3 t
    rw [hpol, h0]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hκ (t : Fin 10) : ∃ κ : F, κ ≠ 0 ∧ s.concDiag t = κ • vsq (s.concLine t) := by
    obtain ⟨i, hi⟩ : ∃ i, s.concLine t i ≠ 0 := by
      by_contra! h0; exact hℓ t (funext h0)
    have hi2 : s.concLine t i ^ 2 ≠ 0 := pow_ne_zero 2 hi
    have hD : s.concDiag t = (s.concDiag t i / s.concLine t i ^ 2) • vsq (s.concLine t) := by
      funext j
      have := conc_rel hproj t i j
      simp only [Pi.smul_apply, smul_eq_mul, vsq]
      field_simp
      linear_combination -this
    refine ⟨s.concDiag t i / s.concLine t i ^ 2, ?_, hD⟩
    intro h0
    rw [h0, zero_smul] at hD
    apply hℓ t
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    rw [hG, hD]
  choose κ hκ0 hκD using hκ
  let f : Fin 10 → Fin 3 → F := fun t => κ t • s.concLine t
  have hfix (t : Fin 10) : G.mulVec (f t) = vsq (f t) := by
    simp only [f, Matrix.mulVec_smul, hG, hκD, vsq_smul, smul_smul, pow_two]
  have hspan3 : finrank F (Submodule.span F (Set.range s.concLine)) = 3 := by
    rw [← s.finrank_polarSpan_firstRow hpol, h3]
  obtain ⟨a, b, c, hind⟩ := exists_three_independent s.concLine hspan3
  let b' : Fin 3 → Fin 3 → F := ![f a, f b, f c]
  have hb' : LinearIndependent F b' := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro d hd
    have h := hind (fun k => d k * ![κ a, κ b, κ c] k) (by
      rw [← hd]
      simp [Fin.sum_univ_three, b', f, smul_smul])
    intro k
    have hk := h k
    have hκk : ![κ a, κ b, κ c] k ≠ 0 := by
      fin_cases k
      · exact hκ0 a
      · exact hκ0 b
      · exact hκ0 c
    exact (mul_eq_zero.mp hk).resolve_right hκk
  have hb'fix (k : Fin 3) : G.mulVec (b' k) = vsq (b' k) := by
    fin_cases k
    · exact hfix a
    · exact hfix b
    · exact hfix c
  have hcl (t : Fin 10) : ∃ cv : Fin 3 → F, (∀ k, cv k = 0 ∨ cv k = 1) ∧
      f t = ∑ k, cv k • b' k :=
    frobenius_fixed_binary G hb' hb'fix (hfix t)
  choose cl hclb hclf using hcl
  have hf0 (t : Fin 10) : f t ≠ 0 := by
    intro h0
    have := congrArg (fun v => (κ t)⁻¹ • v) h0
    simp only [f, smul_smul, inv_mul_cancel₀ (hκ0 t), one_smul, smul_zero] at this
    exact hℓ t this
  have hclmem (t : Fin 10) : cl t ∈ binaryNonzero F := by
    apply mem_binaryNonzero (hclb t)
    intro h0
    apply hf0 t
    rw [hclf t, h0]
    simp
  have hBin := binaryNonzero_card (F := F)
  obtain ⟨u1, -, u2, -, hu12, hcl12⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := (Finset.univ : Finset (Fin 10)))
      (t := binaryNonzero F) (by simp; omega) (f := cl) (fun t _ => hclmem t)
  let R := (Finset.univ.erase u1).erase u2
  have hR : R.card = 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  obtain ⟨u3, hu3, u4, hu4, hu34, hcl34⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := R) (t := binaryNonzero F)
      (by omega) (f := cl) (fun t _ => hclmem t)
  have hu3' := Finset.mem_erase.mp hu3
  have hu4' := Finset.mem_erase.mp hu4
  have hu31 : u3 ≠ u1 := (Finset.mem_erase.mp hu3'.2).1
  have hu41 : u4 ≠ u1 := (Finset.mem_erase.mp hu4'.2).1
  -- proportional polar parts
  have hprop (v w : Fin 10) (hvw : cl v = cl w) :
      polarPart (s.dyad w) = (κ v / κ w) • polarPart (s.dyad v) := by
    have hfvw : f v = f w := by rw [hclf v, hclf w, hvw]
    have hl : s.concLine w = (κ v / κ w) • s.concLine v := by
      have := congrArg (fun z => (κ w)⁻¹ • z) hfvw
      simp only [f, smul_smul, inv_mul_cancel₀ (hκ0 w), one_smul] at this
      rw [← this, div_eq_inv_mul]
    rw [hpol, hpol, hl]
    exact map_smul firstRowAltLin _ _
  let V := Submodule.span F {polarPart (s.dyad u1), polarPart (s.dyad u3)}
  let S : Finset (Fin 10) := {u1, u2, u3, u4}
  have hS : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu34]
    · simp [hu3'.1.symm, hu4'.1.symm]
    · simp [hu12, Ne.symm hu31, Ne.symm hu41]
  have hSV : ∀ t ∈ S, polarPart (s.dyad t) ∈ V := by
    intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · rw [hprop u1 t hcl12]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
    · rw [hprop u3 t hcl34]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hall := s.polar_mem_of_four V S hS hSV
  have hle : s.polarSpan ≤ V := by
    rw [polarSpan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact hall t
  have hV2 : finrank F V ≤ 2 := by
    have := finrank_range_le_card (R := F) (b := ![polarPart (s.dyad u1), polarPart (s.dyad u3)])
    rw [Matrix.range_cons_cons_empty] at this
    exact this.trans_eq (Fintype.card_fin 2)
  have := Submodule.finrank_mono hle
  omega

end RegularSide

end OctonionRank
