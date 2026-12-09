import OctonionRank.LowerBound.ThirteenSingularFourLocal

/-! A three-dimensional space of scalar second inputs on which at most six of the thirteen
active labels survive. Each pivot row of the nonpivot coefficients is a rank-one combination,
hence has at most one nonzero entry or is a multiple of one fixed vector. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

theorem finrank_ker_dual {ψ : Dual F (Vec 4 F)} (hψ : ψ ≠ 0) : finrank F (LinearMap.ker ψ) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : finrank F (LinearMap.range ψ) = 1 := by
    have hsurj : LinearMap.range ψ = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hψ (LinearMap.ext hall)
      rw [LinearMap.range_eq_top]
      intro t
      exact ⟨(t / ψ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    rw [hsurj, finrank_top, Module.finrank_self]
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

namespace SingularFourLocal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) r}

open Classical in
/-- Rows with at most one nonzero nonpivot entry contribute at most one label each. -/
theorem thin_rows_card_le {N : Finset (Fin r)} (C : Fin 4 → Fin r → F) (U : Finset (Fin 4))
    (hthin : ∀ k ∈ U, ∀ i ∈ N, ∀ j ∈ N, C k i ≠ 0 → C k j ≠ 0 → i = j) :
    (N.filter fun t => ∃ k ∈ U, C k t ≠ 0).card ≤ U.card := by
  classical
  have hsub : (N.filter fun t => ∃ k ∈ U, C k t ≠ 0) ⊆ U.biUnion fun k => N.filter (C k · ≠ 0) := by
    intro t ht
    simp only [Finset.mem_filter] at ht
    obtain ⟨htN, k, hk, hC⟩ := ht
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨htN, hC⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ k ∈ U, (N.filter (C k · ≠ 0)).card ≤ ∑ k ∈ U, 1 := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.card_le_one.mpr
        intro i hi j hj
        simp only [Finset.mem_filter] at hi hj
        exact hthin k hk i hi.1 j hj.1 hi.2 hj.2
    _ = U.card := by simp

open Classical in
/-- **Small scalar space.** If exactly thirteen labels are active on the standard totally
singular four-space, some three-dimensional space of scalar second inputs is active on at most
six of them. -/
theorem exists_small_scalar_space [CharP F 2] [IsAlgClosed F] (h13 : (active d).card = 13) :
    ∃ Y : Submodule F (Vec 4 F), finrank F Y = 3 ∧
      ((active d).filter fun t => ∃ y ∈ Y, scalar d t y ≠ 0).card ≤ 6 := by
  classical
  obtain ⟨J, hJ, hJli⟩ := exists_pivots d
  have hJinj : Function.Injective J := fun k m h => hJli.injective (by simp only [h])
  obtain ⟨yv, hyv⟩ := exists_dual_vectors _ hJli
  set N := active d \ Finset.univ.image J with hN
  let E := nonpivotWedge hJ hJinj yv hyv
  have hc : Fintype.card ↥N = 9 := nonpivot_card hJ hJinj h13
  obtain ⟨τ, hτ⟩ := E.rankOne_classification hc
  let C : Fin 4 → Fin r → F := fun k t => scalar d t (yv k)
  have hrow : ∀ k, (∀ i j : ↥N, C k i ≠ 0 → C k j ≠ 0 → i = j) ∨
      ∃ lam : F, ∀ i : ↥N, C k i = lam * τ i := by
    intro k
    apply hτ (fun t => C k t.1) (first d (J k)) (fun ij => -output d (J k) ij)
    intro x ij
    have := row_relation hJ hJinj yv hyv k x ij
    rw [Finset.sum_subtype N (fun _ => Iff.rfl)] at this
    exact this
  have hexp : ∀ t y, scalar d t y = ∑ k, scalar d (J k) y * C k t := fun t y =>
    functional_expansion _ yv hyv (scalar d t) y
  have hpiv : ∀ k t, t = J k → ∀ m, C m t = if m = k then 1 else 0 := by
    intro k t ht m
    rw [ht]
    exact hyv k m |>.trans (by by_cases h : k = m <;> simp [h, eq_comm])
  -- the pivot part of the active set
  have hsplit : ∀ (Y : Submodule F (Vec 4 F)) (S U : Finset (Fin 4)),
      (∀ k, k ∉ S → ∀ y ∈ Y, scalar d (J k) y = 0) →
      (∀ k ∈ U, ∀ i ∈ N, ∀ j ∈ N, C k i ≠ 0 → C k j ≠ 0 → i = j) →
      (∀ t ∈ N, (∀ k ∈ U, C k t = 0) → ∀ y ∈ Y, scalar d t y = 0) →
      ((active d).filter fun t => ∃ y ∈ Y, scalar d t y ≠ 0).card ≤ S.card + U.card := by
    intro Y S U hS hU hcol
    have hsub : ((active d).filter fun t => ∃ y ∈ Y, scalar d t y ≠ 0) ⊆
        S.image J ∪ N.filter fun t => ∃ k ∈ U, C k t ≠ 0 := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      obtain ⟨htA, y, hyY, hy⟩ := ht
      by_cases htJ : t ∈ Finset.univ.image J
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp htJ
        apply Finset.mem_union_left
        apply Finset.mem_image_of_mem
        by_contra hk
        exact hy (hS k hk y hyY)
      · have htN : t ∈ N := Finset.mem_sdiff.mpr ⟨htA, htJ⟩
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨htN, ?_⟩
        by_contra hnone
        push Not at hnone
        exact hy (hcol t htN hnone y hyY)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := S) (f := J)
    have h2 := thin_rows_card_le (N := N) C U hU
    omega
  -- full rows
  let Fr : Finset (Fin 4) := Finset.univ.filter fun k => ¬ ∀ i j : ↥N, C k i ≠ 0 → C k j ≠ 0 → i = j
  have hthin : ∀ k, k ∉ Fr → ∀ i ∈ N, ∀ j ∈ N, C k i ≠ 0 → C k j ≠ 0 → i = j := by
    intro k hk i hi j hj hci hcj
    simp only [Fr, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    have := hk ⟨i, hi⟩ ⟨j, hj⟩ hci hcj
    exact congrArg Subtype.val this
  by_cases hFr : 2 ≤ Fr.card
  · -- several full rows: they are proportional to `τ`
    have hfull : ∀ k ∈ Fr, ∃ lam : F, lam ≠ 0 ∧ ∀ i : ↥N, C k i = lam * τ i := by
      intro k hk
      simp only [Fr, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hrow k with h | ⟨lam, hlam⟩
      · exact absurd h hk
      · refine ⟨lam, ?_, hlam⟩
        rintro rfl
        apply hk
        intro i j hi
        exact absurd (by rw [hlam i, zero_mul]) hi
    choose! lam hlam0 hlam using hfull
    let ψ : Dual F (Vec 4 F) := ∑ k ∈ Fr, lam k • scalar d (J k)
    have hψ : ψ ≠ 0 := by
      intro h0
      obtain ⟨k0, hk0⟩ : Fr.Nonempty := Finset.card_pos.mp (by omega)
      have hli := (Fintype.linearIndependent_iff.mp hJli) (fun k => if k ∈ Fr then lam k else 0)
        (by
          rw [← h0]
          simp only [ψ, ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, Finset.univ_inter]) k0
      simp only [hk0, ↓reduceIte] at hli
      exact hlam0 k0 hk0 hli
    refine ⟨LinearMap.ker ψ, finrank_ker_dual hψ, ?_⟩
    have := hsplit (LinearMap.ker ψ) Finset.univ Frᶜ (fun k hk => absurd (Finset.mem_univ k) hk)
      (fun k hk => hthin k (Finset.mem_compl.mp hk)) (by
        intro t htN hzero y hy
        rw [hexp t y]
        have hψy : ψ y = 0 := hy
        have : ∑ k, scalar d (J k) y * C k t = τ ⟨t, htN⟩ * ψ y := by
          simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [← Finset.sum_add_sum_compl Fr]
          rw [Finset.sum_eq_zero (s := Frᶜ) (fun k hk => by rw [hzero k hk, mul_zero]), add_zero]
          apply Finset.sum_congr rfl
          intro k hk
          rw [show C k t = C k (⟨t, htN⟩ : ↥N) from rfl, hlam k hk ⟨t, htN⟩]
          ring
        rw [this, hψy, mul_zero])
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin] at this
    omega
  · -- at most one full row: kill one pivot and use three thin rows
    push Not at hFr
    obtain ⟨k0, hk0⟩ : ∃ k0, Fr ⊆ {k0} := by
      by_cases hne : Fr.Nonempty
      · obtain ⟨f, hf⟩ := hne
        refine ⟨f, fun k hk => ?_⟩
        rw [Finset.mem_singleton]
        by_contra hkf
        have : ({f, k} : Finset (Fin 4)) ⊆ Fr := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hf
          · exact hk
        have := Finset.card_le_card this
        rw [Finset.card_pair (Ne.symm hkf)] at this
        omega
      · refine ⟨0, fun k hk => absurd ⟨k, hk⟩ hne⟩
    have hψ : scalar d (J k0) ≠ 0 := hJli.ne_zero k0
    refine ⟨LinearMap.ker (scalar d (J k0)), finrank_ker_dual hψ, ?_⟩
    have := hsplit (LinearMap.ker (scalar d (J k0))) (Finset.univ.erase k0)
      (Finset.univ.erase k0)
      (fun k hk y hy => by
        have hkk : k = k0 := by
          by_contra h
          exact hk (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩)
        rw [hkk]
        exact hy)
      (fun k hk => hthin k (fun hkF => (Finset.mem_erase.mp hk).1
        (Finset.mem_singleton.mp (hk0 hkF))))
      (by
        intro t _ hzero y hy
        rw [hexp t y, Finset.sum_eq_single k0]
        · rw [show scalar d (J k0) y = 0 from hy, zero_mul]
        · intro k _ hk
          rw [hzero k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩), mul_zero]
        · simp)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega

end SingularFourLocal

end OctonionRank
