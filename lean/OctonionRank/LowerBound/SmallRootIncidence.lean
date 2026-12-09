import OctonionRank.LowerBound.GaleOverlap

namespace OctonionRank

open Module

variable {F L V : Type*} [Field F] [DecidableEq L]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

omit [DecidableEq L] in
theorem gale_rank_one_span_of_row
    (u : L → V) (A : Finset L) (i : L)
    (hA : finrank F (labelSpan (F := F) u A) = 1)
    (hi : i ∈ A) (hu : u i ≠ 0) :
    Submodule.span F {u i} = labelSpan (F := F) u A := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  · rw [hA,finrank_span_singleton hu]

theorem gale_rank_one_union_of_shared
    (u : L → V) (A B : Finset L)
    (hA : finrank F (labelSpan (F := F) u A) = 1)
    (hB : finrank F (labelSpan (F := F) u B) = 1)
    (i : L) (hi : i ∈ A ∩ B) (hu : u i ≠ 0) :
    finrank F (labelSpan (F := F) u (A ∪ B)) = 1 := by
  let M := Submodule.span F {u i}
  have hM : finrank F M = 1 := finrank_span_singleton hu
  have hEA : M = labelSpan (F := F) u A := gale_rank_one_span_of_row u A i hA (Finset.mem_inter.mp hi).1 hu
  have hEB : M = labelSpan (F := F) u B := gale_rank_one_span_of_row u B i hB (Finset.mem_inter.mp hi).2 hu
  have hU : labelSpan (F := F) u (A ∪ B) = M := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rcases Finset.mem_union.mp hj with hj | hj
      · rw [hEA]
        exact Submodule.subset_span ⟨j,hj,rfl⟩
      · rw [hEB]
        exact Submodule.subset_span ⟨j,hj,rfl⟩
    · rw [hEA]
      exact labelSpan_mono u Finset.subset_union_left
  rw [hU,hM]

omit [DecidableEq L] in
theorem gale_rank_one_has_at_most_three
    (u : L → V) (hFour : ∀ A : Finset L, A.card = 4 →
      2 ≤ finrank F (labelSpan (F := F) u A))
    (A : Finset L) (hA : finrank F (labelSpan (F := F) u A) = 1) :
    A.card ≤ 3 := by
  by_contra! h
  obtain ⟨S,hSub,hCard⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
  have hr := hFour S hCard
  have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) u hSub)
  omega

theorem gale_rank_one_stars_card_bound
    (u : L → V) (A B : Finset L) (l : L) (hl : l ∈ A ∩ B)
    (hFour : ∀ S : Finset L, S.card = 4 → 2 ≤ finrank F (labelSpan (F := F) u S))
    (hu : u l ≠ 0)
    (hA : finrank F (labelSpan (F := F) u A) = 1)
    (hB : finrank F (labelSpan (F := F) u B) = 1) :
    A.card + B.card ≤ 3 + (A ∩ B).card := by
  have hLE := gale_rank_one_has_at_most_three (F := F) u hFour (A ∪ B)
    (gale_rank_one_union_of_shared u A B hA hB l hl hu)
  have hUnion := Finset.card_union_add_card_inter A B
  omega

theorem gale_rank_one_star_overlap_with_independent_pairs
    (u : L → V) (S T : Finset L)
    (hS : finrank F (labelSpan (F := F) u S) = 1)
    (hPairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) u {i,j})) :
    (S ∩ T).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h
  have hi' := Finset.mem_inter.mp hi
  have hj' := Finset.mem_inter.mp hj
  have hRank := hPairs i hi'.2 j hj'.2 hij
  have hSub : ({i,j} : Finset L) ⊆ S := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi'.1
    · rw [Finset.mem_singleton.mp hk]
      exact hj'.1
  have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) u hSub)
  omega

theorem gale_star_rank_not_one_of_independent_pairs
    (u : L → V) (S : Finset L) (hS : S.card = 3)
    (hPairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) u {i,j})) :
    finrank F (labelSpan (F := F) u S) ≠ 1 := by
  intro he
  have h := gale_rank_one_star_overlap_with_independent_pairs (F := F) u S S he hPairs
  rw [Finset.inter_self,hS] at h
  omega

variable {R V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
variable [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]

theorem small_gale_stars_compatible
    (I : R → Finset L) (f : L → V₁) (g : L → V₂)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hF4 : ∀ S : Finset L, S.card = 4 → 2 ≤ finrank F (labelSpan (F := F) f S))
    (hG4 : ∀ S : Finset L, S.card = 4 → 2 ≤ finrank F (labelSpan (F := F) g S))
    (hDistinct : ∀ x y, x ≠ y → I x ≠ I y)
    (hTwo : ∀ x, (I x).card = 2 →
      finrank F (labelSpan (F := F) f (I x)) = 1 ∧ finrank F (labelSpan (F := F) g (I x)) = 1)
    (hThree : ∀ x, (I x).card = 3 →
      (finrank F (labelSpan (F := F) f (I x)) = 1 ∧
        ∀ i ∈ I x, ∀ j ∈ I x, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) g {i,j})) ∨
      (finrank F (labelSpan (F := F) g (I x)) = 1 ∧
        ∀ i ∈ I x, ∀ j ∈ I x, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) f {i,j})))
    (hSmall : ∀ x, (I x).card = 2 ∨ (I x).card = 3) :
    ∀ x y, x ≠ y → (I x ∩ I y).Nonempty →
      (I x ∩ I y).card = 1 ∧ (I x).card = (I y).card ∧
      ((I x).card = 3 →
        (finrank F (labelSpan (F := F) f (I x)) = 1 ↔
          finrank F (labelSpan (F := F) g (I y)) = 1)) := by
  classical
  intro x y hxy hNonempty
  let A := I x
  let B := I y
  change (A ∩ B).Nonempty at hNonempty
  obtain ⟨l,hl⟩ := hNonempty
  have hd := hDistinct x y hxy
  have hUnion := Finset.card_union_add_card_inter A B
  have hLeA := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hLeB := Finset.card_le_card (Finset.inter_subset_right : A ∩ B ⊆ B)
  have hPositive : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨l,hl⟩
  have hNoAll (n : ℕ) (hA : A.card = n) (hB : B.card = n) : (A ∩ B).card ≠ n := by
    intro he
    have hX := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : A ∩ B ⊆ A) (by omega)
    have hY := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : A ∩ B ⊆ B) (by omega)
    exact hd (hX.symm.trans hY)
  change (A ∩ B).card = 1 ∧ A.card = B.card ∧
    (A.card = 3 → (finrank F (labelSpan (F := F) f A) = 1 ↔
      finrank F (labelSpan (F := F) g B) = 1))
  have hx := hSmall x
  have hy := hSmall y
  change A.card = 2 ∨ A.card = 3 at hx
  change B.card = 2 ∨ B.card = 3 at hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hn := hNoAll 2 hx hy
    exact ⟨by omega,hx.trans hy.symm,fun h => False.elim (by omega)⟩
  · obtain ⟨hAf,hAg⟩ := hTwo x hx
    rcases hThree y hy with ⟨hBf,hBP⟩ | ⟨hBg,hBP⟩
    · have h := gale_rank_one_stars_card_bound (F := F) f A B l hl hF4 (hf l) hAf hBf
      have h' := gale_rank_one_star_overlap_with_independent_pairs (F := F) g A B hAg hBP
      omega
    · have h := gale_rank_one_stars_card_bound (F := F) g A B l hl hG4 (hg l) hAg hBg
      have h' := gale_rank_one_star_overlap_with_independent_pairs (F := F) f A B hAf hBP
      omega
  · obtain ⟨hBf,hBg⟩ := hTwo y hy
    rcases hThree x hx with ⟨hAf,hAP⟩ | ⟨hAg,hAP⟩
    · have h := gale_rank_one_stars_card_bound (F := F) f A B l hl hF4 (hf l) hAf hBf
      have h' := gale_rank_one_star_overlap_with_independent_pairs (F := F) g B A hBg hAP
      rw [Finset.inter_comm] at h'
      omega
    · have h := gale_rank_one_stars_card_bound (F := F) g A B l hl hG4 (hg l) hAg hBg
      have h' := gale_rank_one_star_overlap_with_independent_pairs (F := F) f B A hBf hAP
      rw [Finset.inter_comm] at h'
      omega
  · have hn := hNoAll 3 hx hy
    rcases hThree x hx with ⟨hAf,hAP⟩ | ⟨hAg,hAP⟩ <;>
      rcases hThree y hy with ⟨hBf,hBP⟩ | ⟨hBg,hBP⟩
    · have h := gale_rank_one_stars_card_bound (F := F) f A B l hl hF4 (hf l) hAf hBf
      omega
    · have h := gale_rank_one_star_overlap_with_independent_pairs (F := F) f A B hAf hBP
      exact ⟨by omega,hx.trans hy.symm,fun _ => ⟨fun _ => hBg,fun _ => hAf⟩⟩
    · have h := gale_rank_one_star_overlap_with_independent_pairs (F := F) g A B hAg hBP
      have hF := gale_star_rank_not_one_of_independent_pairs (F := F) f A hx hAP
      have hG := gale_star_rank_not_one_of_independent_pairs (F := F) g B hy hBP
      exact ⟨by omega,hx.trans hy.symm,fun _ =>
        ⟨fun he => False.elim (hF he),fun he => False.elim (hG he)⟩⟩
    · have h := gale_rank_one_stars_card_bound (F := F) g A B l hl hG4 (hg l) hAg hBg
      omega

theorem labelSpan_finrank_le_two_of_every_three
    (u : L → V) (S : Finset L)
    (hSmall : ∀ T : Finset L, T ⊆ S → T.card = 3 →
      finrank F (labelSpan (F := F) u T) ≤ 2) :
    finrank F (labelSpan (F := F) u S) ≤ 2 := by
  classical
  by_contra! h
  have hEx (T : Finset L) (hT : finrank F (labelSpan (F := F) u T) ≤ 2) :
      ∃ i ∈ S, u i ∉ labelSpan (F := F) u T := by
    by_contra! hn
    have hLe : labelSpan (F := F) u S ≤ labelSpan (F := F) u T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hn i hi
    have hl := Submodule.finrank_mono hLe
    omega
  have hEmpty : finrank F (labelSpan (F := F) u ∅) = 0 := by
    rw [labelSpan,Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot]
  obtain ⟨i,hi,hi0⟩ := hEx ∅ (hEmpty.trans_le (by decide))
  have h₁ : finrank F (labelSpan (F := F) u {i}) = 1 := by
    rw [show ({i} : Finset L) = insert i ∅ from rfl,labelSpan_insert,
      Submodule.finrank_sup_span_singleton hi0,hEmpty]
  obtain ⟨j,hj,hj0⟩ := hEx {i} (h₁.trans_le (by decide))
  have hji : j ≠ i := by
    intro he
    apply hj0
    rw [he]
    exact Submodule.subset_span ⟨i,Finset.mem_singleton_self _,rfl⟩
  have h₂ : finrank F (labelSpan (F := F) u {j,i}) = 2 := by
    rw [labelSpan_insert,Submodule.finrank_sup_span_singleton hj0,h₁]
  obtain ⟨k,hk,hk0⟩ := hEx {j,i} h₂.le
  have hk' : k ∉ ({j,i} : Finset L) := fun he => hk0 (Submodule.subset_span ⟨k,he,rfl⟩)
  have hT : ({k,j,i} : Finset L) ⊆ S :=
    Finset.insert_subset hk (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hi))
  have hT3 : ({k,j,i} : Finset L).card = 3 := by
    rw [Finset.card_insert_of_notMem hk',Finset.card_insert_of_notMem (by simp [hji]),
      Finset.card_singleton]
  have hf := hSmall {k,j,i} hT hT3
  rw [labelSpan_insert,Submodule.finrank_sup_span_singleton hk0,h₂] at hf
  omega

theorem three_regular_bipartite_card_eq
    {W : Type*} [DecidableEq W] (P Q : Finset W) (adj : W → W → Prop) [DecidableRel adj]
    (hP : ∀ p ∈ P, (Q.filter (adj p)).card = 3)
    (hQ : ∀ q ∈ Q, (P.filter (fun p => adj p q)).card = 3) :
    P.card = Q.card := by
  have hSum : P.card * 3 = Q.card * 3 := by
    have h₁ : ∑ p ∈ P, ∑ q ∈ Q, (if adj p q then (1 : ℕ) else 0) = P.card * 3 := by
      simp_rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (Finset.sum_congr rfl hP).trans (by simp)
    have h₂ : ∑ q ∈ Q, ∑ p ∈ P, (if adj p q then (1 : ℕ) else 0) = Q.card * 3 := by
      simp_rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (Finset.sum_congr rfl hQ).trans (by simp)
    rw [← h₁,Finset.sum_comm,h₂]
  omega

theorem three_regular_bipartite_neighbors_cover_triples
    {W : Type*} [DecidableEq W] (P Q : Finset W) (adj : W → W → Prop) [DecidableRel adj]
    (hP : ∀ p ∈ P, (Q.filter (adj p)).card = 3)
    (hQ : ∀ q ∈ Q, (P.filter (fun p => adj p q)).card = 3)
    (hPmax : P.card ≤ 4) (hPnon : P.Nonempty) (T : Finset W) (hT : T ⊆ P) (hc : T.card = 3) :
    ∃ q ∈ Q, T = P.filter (fun p => adj p q) := by
  have hEq := three_regular_bipartite_card_eq P Q adj hP hQ
  have hQnon : Q.Nonempty := Finset.card_pos.mp (hEq ▸ Finset.card_pos.mpr hPnon)
  have hCase : P.card = 3 ∨ P.card = 4 := by
    have hle := Finset.card_le_card hT
    omega
  rcases hCase with he | he
  · obtain ⟨q,hq⟩ := hQnon
    refine ⟨q,hq,?_⟩
    calc
      T = P := Finset.eq_of_subset_of_card_le hT (by omega)
      _ = P.filter (fun p => adj p q) :=
        (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hQ q hq,he])).symm
  · have hOne : (P \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hT,he,hc]
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hOne
    have hpP : p ∈ P := by
      have hp' : p ∈ P \ T := by simp [hp]
      exact (Finset.mem_sdiff.mp hp').1
    have hMiss : (Q \ Q.filter (adj p)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),hP p hpP]
      omega
    obtain ⟨q,hq⟩ := hMiss
    obtain ⟨hqQ,hqNot⟩ := Finset.mem_sdiff.mp hq
    have hn : ¬ adj p q := fun h => hqNot (Finset.mem_filter.mpr ⟨hqQ,h⟩)
    refine ⟨q,hqQ,(Finset.eq_of_subset_of_card_le ?_ (by rw [hQ q hqQ,hc])).symm⟩
    intro x hx
    obtain ⟨hxP,hxAdj⟩ := Finset.mem_filter.mp hx
    by_contra h
    have hx' : x ∈ P \ T := Finset.mem_sdiff.mpr ⟨hxP,h⟩
    rw [hp] at hx'
    exact hn ((Finset.mem_singleton.mp hx') ▸ hxAdj)

end OctonionRank
