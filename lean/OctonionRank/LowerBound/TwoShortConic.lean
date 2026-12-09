import OctonionRank.LowerBound.SmoothConicSupports

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The support contradiction in the two-octic case. The four inputs to
this argument are the bridge-kernel inputs from the four distinct
copy eigenlines. -/
theorem zorn_two_short_four_bridge_inputs_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q : Vec 8 F) (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q))
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEP : Disjoint E (activeLabels d p)) (hEQ : Disjoint E (activeLabels d q))
    (hFive : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (y : Fin 4 → Vec 8 F) (hy : ∀ k, y k ≠ 0) (hyq : ∀ k, zornNorm (y k) = 0)
    (hDist : ∀ k l, k ≠ l → ∀ s : F, y l ≠ s • y k)
    (i j : Fin 4 → Fin 18) (hi : ∀ k, i k ∈ activeLabels d p) (hj : ∀ k, j k ∈ activeLabels d q)
    (hSupport : ∀ k, activeVectorLabels d.b (y k) ⊆ E ∪ {i k,j k}) :
    False := by
  classical
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hShort (k : Fin 4) : (activeVectorLabels d.b (y k)).card = 4 := by
    let A := activeVectorLabels d.b (y k)
    let P : Finset (Fin 18) := {i k,j k}
    have hP2 : P.card = 2 := by
      have hn : i k ≠ j k := fun h => Finset.disjoint_left.mp hPQ (hi k) (h.symm ▸ hj k)
      simp [P,hn]
    have hDisEP : Disjoint E P := Finset.disjoint_left.mpr (fun w hw hn => by
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact Finset.disjoint_left.mp hEP hw (hi k)
      · have he := Finset.mem_singleton.mp hn
        rw [he] at hw
        exact Finset.disjoint_left.mp hEQ hw (hj k))
    have hE8 : (E ∪ P).card = 8 := by rw [Finset.card_union_of_disjoint hDisEP,hE,hP2]
    have hMax : A.card ≤ 8 := (Finset.card_le_card (hSupport k)).trans_eq hE8
    have hNot8 : A.card ≠ 8 := by
      intro h8
      have hEq : A = E ∪ P :=
        Finset.eq_of_subset_of_card_le (hSupport k) (hE8.trans h8.symm).le
      have hIncl : E ⊆ A ∩ E := by
        rw [hEq]
        exact Finset.subset_inter Finset.subset_union_left (Finset.Subset.refl _)
      have h5 : 5 ≤ (A ∩ E).card :=
        (by decide : 5 ≤ 6).trans (hE ▸ Finset.card_le_card hIncl)
      have hiA : i k ∈ A := by rw [hEq]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
      have hjA : j k ∈ A := by
        rw [hEq]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have h7 := rank_seven_of_five_circuit_labels_and_two_short_labels d p q E A hEP hEQ hPQ
        hFive h5 (i k) (j k) (Finset.mem_inter.mpr ⟨hiA,hi k⟩) (Finset.mem_inter.mpr ⟨hjA,hj k⟩)
      have h6 : finrank F (labelSpan (F := F) d.a A) = 6 :=
        (zorn_second_null_eight_label_exact_ranks d (hy k) (hyq k) h8).1
      omega
    have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero (hy k))
    change 4 ≤ (activeLabels d.toZornTrilinear.swapFirstSecond.toCoordinate (zornConjugate (y k))).card at h4
    rw [zorn_swapFirstSecond_active] at h4
    change 4 ≤ A.card at h4
    obtain ⟨h5,h6,h7⟩ := hNoSecond (y k) (hy k) (hyq k)
    change A.card ≠ 5 at h5
    change A.card ≠ 6 at h6
    change A.card ≠ 7 at h7
    change A.card = 4
    omega
  let K := E ∪ activeLabels d p ∪ activeLabels d q
  have hK : K.card ≤ 14 := by
    have h₀ := Finset.card_union_le E (activeLabels d p)
    have h₁ := Finset.card_union_le (E ∪ activeLabels d p) (activeLabels d q)
    change (E ∪ activeLabels d p ∪ activeLabels d q).card ≤ 14
    omega
  have hY (k : Fin 4) : activeLabels e (zornConjugate (y k)) = activeVectorLabels d.b (y k) :=
    zorn_swapFirstSecond_active d (y k)
  have hDist' (k l : Fin 4) (hkl : k ≠ l) (s : F) :
      zornConjugate (y l) ≠ s • zornConjugate (y k) := by
    intro h
    apply hDist k l hkl s
    apply Function.LeftInverse.injective zornConjugate_involutive
    change zornConjugate (y l) = zornConjugateLinear (s • y k)
    rwa [map_smul]
  have h16 := zorn_four_short_supports_need_sixteen e (fun k => zornConjugate (y k))
    (fun k => zornConjugate_ne_zero (hy k)) hDist'
    (fun k => (congrArg Finset.card (hY k)).trans (hShort k)) K (by
      intro k
      rw [hY]
      apply (hSupport k).trans
      intro w hw
      rcases Finset.mem_union.mp hw with he | hi'
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl he)))
      · rcases Finset.mem_insert.mp hi' with rfl | hj'
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hi k))))
        · have he := Finset.mem_singleton.mp hj'
          rw [he]
          exact Finset.mem_union.mpr (Or.inr (hj k)))
  omega

end OctonionRank
