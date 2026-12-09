import OctonionRank.LowerBound.RegularTenFlatBlocks

/-! The two local frames of a canonical regular ten-label flat and the cancellation of
the off-diagonal frame coefficients in the nonlocal diagonal blocks. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem dot_comm' {n : ℕ} (a b : Vec n F) : dot a b = dot b a := by
  simp only [dot, mul_comm]

theorem dot_sum_smul {n r : ℕ} (b : Vec n F) (w : Fin r → F) (c : Fin r → Vec n F) :
    dot b (∑ t, w t • c t) = ∑ t, w t * dot b (c t) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  ring

section Canonical

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

theorem regularTenFlat_first_cross_zero [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s₁ s₂ : Fin 18} (h₁ : s₁ ∈ regularTenFlatFirstLocal d) (h₂ : s₂ ∈ regularTenFlatFirstLocal d)
    (hne : s₁ ≠ s₂) (v : Vec 6 F) :
    ∑ t, dot (d.a t) (regularTenFlatEmbed v) * dot (d.b t) (d.c s₁) * dot (d.b s₂) (d.c t) = 0 := by
  classical
  have hZero : dot (d.b s₂) (zorn (regularTenFlatEmbed v) (d.c s₁)) = 0 := by
    simp only [dot]
    apply Finset.sum_eq_zero
    intro o _
    by_cases ho : o.val < 4
    · rw [zorn_embed_first_block_output v
        (fun j hj => (regularTenFlat_firstLocal_support h h₁ j hj).2) o ho, mul_zero]
    · rw [(regularTenFlat_firstLocal_support h h₂ o (by omega)).1, zero_mul]
  rw [zorn_eq_decomposition_sum d, dot_sum_smul] at hZero
  rw [← hZero]

theorem regularTenFlat_last_cross_zero [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s₁ s₂ : Fin 18} (h₁ : s₁ ∈ regularTenFlatLastLocal d) (h₂ : s₂ ∈ regularTenFlatLastLocal d)
    (hne : s₁ ≠ s₂) (v : Vec 6 F) :
    ∑ t, dot (d.a t) (regularTenFlatEmbed v) * dot (d.b t) (d.c s₁) * dot (d.b s₂) (d.c t) = 0 := by
  classical
  have hZero : dot (d.b s₂) (zorn (regularTenFlatEmbed v) (d.c s₁)) = 0 := by
    simp only [dot]
    apply Finset.sum_eq_zero
    intro o _
    by_cases ho : 4 ≤ o.val
    · rw [zorn_embed_last_block_output v
        (fun j hj => (regularTenFlat_lastLocal_support h h₁ j hj).2) o ho, mul_zero]
    · rw [(regularTenFlat_lastLocal_support h h₂ o (by omega)).1, zero_mul]
  rw [zorn_eq_decomposition_sum d, dot_sum_smul] at hZero
  rw [← hZero]

theorem regularTenFlat_first_cross_local_vanish [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s₁ s₂ : Fin 18} (h₁ : s₁ ∈ regularTenFlatFirstLocal d) (h₂ : s₂ ∈ regularTenFlatFirstLocal d)
    (hne : s₁ ≠ s₂) {t : Fin 18} (ht : t ∉ T) :
    dot (d.b t) (d.c s₁) * dot (d.b s₂) (d.c t) = 0 := by
  rcases regularTenFlat_not_mem_flat h ht with h0 | h7
  · by_cases hts : t = s₁
    · subst hts
      have := regularTenFlat_firstLocal_dual h h₂ h₁
      rw [if_neg (Ne.symm hne)] at this
      have ha := (mem_regularTenFlatFirstLocal s₂).1 h₂
      rw [(mul_eq_zero.mp this).resolve_left ha, mul_zero]
    · have := regularTenFlat_firstLocal_dual h h0 h₁
      rw [if_neg hts] at this
      have ha := (mem_regularTenFlatFirstLocal t).1 h0
      rw [(mul_eq_zero.mp this).resolve_left ha, zero_mul]
  · rw [regularTenFlat_dot_first_block (fun j hj => (regularTenFlat_firstLocal_support h h₁ j hj).2)]
    have hb : (fun k => d.b t (regularTenFlatFirstIndex k)) = 0 := by
      funext k
      exact (regularTenFlat_lastLocal_support h h7 _ (regularTenFlatFirstIndex_lt k)).1
    rw [hb]
    simp [dot]

theorem regularTenFlat_last_cross_local_vanish [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s₁ s₂ : Fin 18} (h₁ : s₁ ∈ regularTenFlatLastLocal d) (h₂ : s₂ ∈ regularTenFlatLastLocal d)
    (hne : s₁ ≠ s₂) {t : Fin 18} (ht : t ∉ T) :
    dot (d.b t) (d.c s₁) * dot (d.b s₂) (d.c t) = 0 := by
  rcases regularTenFlat_not_mem_flat h ht with h0 | h7
  · rw [regularTenFlat_dot_last_block (fun j hj => (regularTenFlat_lastLocal_support h h₁ j hj).2)]
    have hb : (fun k => d.b t (regularTenFlatLastIndex k)) = 0 := by
      funext k
      exact (regularTenFlat_firstLocal_support h h0 _ (regularTenFlatLastIndex_ge k)).1
    rw [hb]
    simp [dot]
  · by_cases hts : t = s₁
    · subst hts
      have := regularTenFlat_lastLocal_dual h h₂ h₁
      rw [if_neg (Ne.symm hne)] at this
      have ha := (mem_regularTenFlatLastLocal s₂).1 h₂
      rw [(mul_eq_zero.mp this).resolve_left ha, mul_zero]
    · have := regularTenFlat_lastLocal_dual h h7 h₁
      rw [if_neg hts] at this
      have ha := (mem_regularTenFlatLastLocal t).1 h7
      rw [(mul_eq_zero.mp this).resolve_left ha, zero_mul]

theorem regularTenFlat_dot_alpha [CharP F 2] (h : ZornRegularTenFlatCanonical d T) (i : Fin 10)
    (v : Vec 6 F) : dot ((regularTenFlatPairedData h).α i) v =
      dot (d.a (T.orderEmbOfFin h.2.1 i)) (regularTenFlatEmbed v) := by
  simp [regularTenFlatPairedData, dot, Fin.sum_univ_six, Fin.sum_univ_eight, regularTenFlatEmbed]

/-- The local frames and diagonal-block constraints of a canonical regular ten-label flat. -/
noncomputable def regularTenFlatDiagonalFrames [CharP F 2] (h : ZornRegularTenFlatCanonical d T) :
    RegularDiagonalFrames (regularTenFlatPairedData h) where
  p₁ i k := d.c ((regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1 i)
    (regularTenFlatFirstIndex k)
  q₁ j k := d.b ((regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1 j)
    (regularTenFlatFirstIndex k)
  p₂ i k := d.c ((regularTenFlatLastLocal d).orderEmbOfFin (regularTenFlat_local_cards h).2.1 i)
    (regularTenFlatLastIndex k)
  q₂ j k := d.b ((regularTenFlatLastLocal d).orderEmbOfFin (regularTenFlat_local_cards h).2.1 j)
    (regularTenFlatLastIndex k)
  dual₁ i j hij := by
    set σ := (regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).1 i
    have hj := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).1 j
    have hD := regularTenFlat_firstLocal_dual h hj hi
    rw [if_neg (fun e => hij (σ.injective e).symm)] at hD
    rw [dot_comm', ← regularTenFlat_dot_first_block
      (fun k hk => (regularTenFlat_firstLocal_support h hi k hk).2)]
    exact (mul_eq_zero.mp hD).resolve_left ((mem_regularTenFlatFirstLocal _).1 hj)
  dual₁_self i := by
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).1 i
    have hD := regularTenFlat_firstLocal_dual h hi hi
    rw [if_pos rfl] at hD
    rw [dot_comm', ← regularTenFlat_dot_first_block
      (fun k hk => (regularTenFlat_firstLocal_support h hi k hk).2)]
    exact right_ne_zero_of_mul (hD ▸ one_ne_zero)
  dual₂ i j hij := by
    set σ := (regularTenFlatLastLocal d).orderEmbOfFin (regularTenFlat_local_cards h).2.1
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).2.1 i
    have hj := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).2.1 j
    have hD := regularTenFlat_lastLocal_dual h hj hi
    rw [if_neg (fun e => hij (σ.injective e).symm)] at hD
    rw [dot_comm', ← regularTenFlat_dot_last_block
      (fun k hk => (regularTenFlat_lastLocal_support h hi k hk).2)]
    exact (mul_eq_zero.mp hD).resolve_left ((mem_regularTenFlatLastLocal _).1 hj)
  dual₂_self i := by
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).2.1 i
    have hD := regularTenFlat_lastLocal_dual h hi hi
    rw [if_pos rfl] at hD
    rw [dot_comm', ← regularTenFlat_dot_last_block
      (fun k hk => (regularTenFlat_lastLocal_support h hi k hk).2)]
    exact right_ne_zero_of_mul (hD ▸ one_ne_zero)
  diag₁ i j hij v := by
    set σ := (regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).1 i
    have hj := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).1 j
    have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
    have hZ := regularTenFlat_first_cross_zero h hi hj hne v
    rw [regularTenFlat_sum_over_flat h] at hZ
    · rw [← hZ]
      apply Finset.sum_congr rfl
      intro u _
      rw [regularTenFlat_dot_alpha h u v]
      congr 1
      · congr 1
        exact (regularTenFlat_dot_first_block
          (fun k hk => (regularTenFlat_firstLocal_support h hi k hk).2)).symm
      · rw [dot_comm' (d.b _)]
        exact (regularTenFlat_dot_first_block
          (fun k hk => (regularTenFlat_firstLocal_support h hj k hk).1)).symm
    · intro t ht
      rw [mul_assoc, regularTenFlat_first_cross_local_vanish h hi hj hne ht, mul_zero]
  diag₂ i j hij v := by
    set σ := (regularTenFlatLastLocal d).orderEmbOfFin (regularTenFlat_local_cards h).2.1
    have hi := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).2.1 i
    have hj := Finset.orderEmbOfFin_mem _ (regularTenFlat_local_cards h).2.1 j
    have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
    have hZ := regularTenFlat_last_cross_zero h hi hj hne v
    rw [regularTenFlat_sum_over_flat h] at hZ
    · rw [← hZ]
      apply Finset.sum_congr rfl
      intro u _
      rw [regularTenFlat_dot_alpha h u v]
      congr 1
      · congr 1
        exact (regularTenFlat_dot_last_block
          (fun k hk => (regularTenFlat_lastLocal_support h hi k hk).2)).symm
      · rw [dot_comm' (d.b _)]
        exact (regularTenFlat_dot_last_block
          (fun k hk => (regularTenFlat_lastLocal_support h hj k hk).1)).symm
    · intro t ht
      rw [mul_assoc, regularTenFlat_last_cross_local_vanish h hi hj hne ht, mul_zero]

end Canonical

end OctonionRank
