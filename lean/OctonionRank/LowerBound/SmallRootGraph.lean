import OctonionRank.LowerBound.SmallRootIncidence
import OctonionRank.LowerBound.RootIncidenceCounts

namespace OctonionRank

open Module
open scoped BigOperators

variable {R L : Type*} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

def rootAdjacent (I : R → Finset L) (x y : R) : Prop :=
  x ≠ y ∧ (I x ∩ I y).Nonempty

instance (I : R → Finset L) : DecidableRel (rootAdjacent I) := fun x y => by
  unfold rootAdjacent
  infer_instance

omit [Fintype R] [DecidableEq R] [Fintype L] in
theorem root_adjacent_comm (I : R → Finset L) (x y : R) :
    rootAdjacent I x y ↔ rootAdjacent I y x := by
  simp [rootAdjacent,ne_comm,Finset.inter_comm]

theorem small_root_three_color_counts
    (I : R → Finset L) (hL : Fintype.card L = 12)
    (hRoots : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2)
    (hSimple : ∀ x y, x ≠ y → (I x ∩ I y).card ≤ 1)
    (mark : R → Bool)
    (hSizes : ∀ x, (I x).card = 2 ∨ (I x).card = 3)
    (hCompat : ∀ x y, rootAdjacent I x y →
      (I x).card = (I y).card ∧ ((I x).card = 3 → mark x ≠ mark y)) :
    let P := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = true
    let Q := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = false
    let U := Finset.univ.filter fun x => (I x).card = 2
    (∀ x ∈ P, (Q.filter (rootAdjacent I x)).card = 3) ∧
    (∀ y ∈ Q, (P.filter (fun x => rootAdjacent I x y)).card = 3) ∧
    P.card = Q.card ∧ P.card ≤ 4 ∧ 2 * U.card + 6 * P.card = 24 := by
  classical
  dsimp only
  let P := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = true
  let Q := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = false
  let U := Finset.univ.filter fun x => (I x).card = 2
  have hPQ (x : R) (hx : x ∈ P) (y : R) (hy : rootAdjacent I x y) : y ∈ Q := by
    obtain ⟨h₁,h₂⟩ := hCompat x y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hY := h₂ hx'.1
    rw [hx'.2] at hY
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁.symm.trans hx'.1, by simpa using hY.symm⟩
  have hQP (y : R) (hy : y ∈ Q) (x : R) (hx : rootAdjacent I y x) : x ∈ P := by
    obtain ⟨h₁,h₂⟩ := hCompat y x hx
    have hy' := (Finset.mem_filter.mp hy).2
    have hX := h₂ hy'.1
    rw [hy'.2] at hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁.symm.trans hy'.1, by simpa using hX.symm⟩
  have hNP (x : R) (hx : x ∈ P) : (Q.filter (rootAdjacent I x)).card = 3 := by
    have he : Q.filter (rootAdjacent I x) = Finset.univ.filter (rootAdjacent I x) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨hPQ x hx y h,h⟩⟩
    rw [he]
    change (Finset.univ.filter fun y => x ≠ y ∧ (I x ∩ I y).Nonempty).card = 3
    exact (simple_root_neighbor_card I hRoots hSimple x).trans (Finset.mem_filter.mp hx).2.1
  have hNQ (y : R) (hy : y ∈ Q) : (P.filter (fun x => rootAdjacent I x y)).card = 3 := by
    have he : P.filter (fun x => rootAdjacent I x y) = Finset.univ.filter (rootAdjacent I y) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => (root_adjacent_comm I x y).mp h.2,
        fun h => ⟨hQP y hy x h,(root_adjacent_comm I x y).mpr h⟩⟩
    rw [he]
    change (Finset.univ.filter fun x => y ≠ x ∧ (I y ∩ I x).Nonempty).card = 3
    exact (simple_root_neighbor_card I hRoots hSimple y).trans (Finset.mem_filter.mp hy).2.1
  have hEq := three_regular_bipartite_card_eq P Q (rootAdjacent I) hNP hNQ
  have hpq : Disjoint P Q := Finset.disjoint_left.mpr (fun x hx hy => by
    have h := (Finset.mem_filter.mp hy).2.2
    rw [(Finset.mem_filter.mp hx).2.2] at h
    exact Bool.noConfusion h)
  have hu : Disjoint U (P ∪ Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' : (I x).card = 2 := (Finset.mem_filter.mp hx).2
    have hy' : (I x).card = 3 := (Finset.mem_union.mp hy).elim
      (fun h => (Finset.mem_filter.mp h).2.1) (fun h => (Finset.mem_filter.mp h).2.1)
    omega
  have hFull : U ∪ (P ∪ Q) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ,iff_true,Finset.mem_union]
    rcases hSizes x with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · cases e : mark x
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,e⟩))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,e⟩))
  have hSum := root_incidence_total I hRoots
  rw [hL, ← hFull,Finset.sum_union hu,Finset.sum_union hpq] at hSum
  have hSU : ∑ x ∈ U, (I x).card = 2 * U.card := by
    exact (Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)).trans (by rw [Finset.sum_const,Nat.nsmul_eq_mul,mul_comm])
  have hSP : ∑ x ∈ P, (I x).card = 3 * P.card := by
    exact (Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2.1)).trans (by rw [Finset.sum_const,Nat.nsmul_eq_mul,mul_comm])
  have hSQ : ∑ x ∈ Q, (I x).card = 3 * Q.card := by
    exact (Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2.1)).trans (by rw [Finset.sum_const,Nat.nsmul_eq_mul,mul_comm])
  rw [hSU,hSP,hSQ,← hEq] at hSum
  change (∀ x ∈ P, (Q.filter (rootAdjacent I x)).card = 3) ∧
    (∀ y ∈ Q, (P.filter (fun x => rootAdjacent I x y)).card = 3) ∧
    P.card = Q.card ∧ P.card ≤ 4 ∧ 2 * U.card + 6 * P.card = 24
  exact ⟨hNP,hNQ,hEq,by omega,by omega⟩

omit [Fintype R] [Fintype L] in
theorem gale_rank_on_cubic_color_labels_le_two
    {V : Type*} {F : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (I : R → Finset L) (u : L → V) (hu : ∀ i, u i ≠ 0)
    (P Q : Finset R)
    (hP : ∀ p ∈ P, (Q.filter (rootAdjacent I p)).card = 3)
    (hQ : ∀ q ∈ Q, (P.filter (fun p => rootAdjacent I p q)).card = 3)
    (hPmax : P.card ≤ 4) (hPnon : P.Nonempty)
    (hNonempty : ∀ x, (I x).Nonempty)
    (hRankP : ∀ p ∈ P, finrank F (labelSpan (F := F) u (I p)) = 1)
    (hRankQ : ∀ q ∈ Q, finrank F (labelSpan (F := F) u (I q)) ≤ 2) :
    finrank F (labelSpan (F := F) u (P.biUnion I)) ≤ 2 := by
  classical
  let k (x : R) : L := (hNonempty x).choose
  let v (x : R) := u (k x)
  have hk (x : R) : k x ∈ I x := (hNonempty x).choose_spec
  have hLine (x : R) (hx : x ∈ P) : Submodule.span F {v x} = labelSpan (F := F) u (I x) :=
    gale_rank_one_span_of_row u (I x) (k x) (hRankP x hx) (hk x) (hu (k x))
  have hTriple (T : Finset R) (hT : T ⊆ P) (h3 : T.card = 3) :
      finrank F (labelSpan (F := F) v T) ≤ 2 := by
    obtain ⟨q,hq,hEq⟩ := three_regular_bipartite_neighbors_cover_triples P Q (rootAdjacent I)
      hP hQ hPmax hPnon T hT h3
    have hSub : labelSpan (F := F) v T ≤ labelSpan (F := F) u (I q) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      have hx' := hEq ▸ hx
      obtain ⟨hxP,hAdj⟩ := Finset.mem_filter.mp hx'
      obtain ⟨l,hl⟩ := hAdj.2
      have hL := gale_rank_one_span_of_row (F := F) u (I x) l (hRankP x hxP)
        (Finset.mem_inter.mp hl).1 (hu l)
      have hV : v x ∈ labelSpan (F := F) u (I x) := Submodule.subset_span ⟨k x,hk x,rfl⟩
      rw [← hL] at hV
      have hMem : u l ∈ labelSpan (F := F) u (I q) :=
        Submodule.subset_span ⟨l,(Finset.mem_inter.mp hl).2,rfl⟩
      exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMem)) hV
    exact (Submodule.finrank_mono hSub).trans (hRankQ q hq)
  have hV := labelSpan_finrank_le_two_of_every_three (F := F) v P hTriple
  have hS : labelSpan (F := F) u (P.biUnion I) ≤ labelSpan (F := F) v P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
    have h : u i ∈ labelSpan (F := F) u (I x) := Submodule.subset_span ⟨i,hix,rfl⟩
    rw [← hLine x hx] at h
    have hMem : v x ∈ labelSpan (F := F) v P := Submodule.subset_span ⟨x,hx,rfl⟩
    exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMem)) h
  exact (Submodule.finrank_mono hS).trans hV

theorem small_root_gale_rank_four_excludes_cubic
    {V F : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (I : R → Finset L) (hL : Fintype.card L = 12)
    (hRoots : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2)
    (hSimple : ∀ x y, x ≠ y → (I x ∩ I y).card ≤ 1)
    (mark : R → Bool)
    (hSizes : ∀ x, (I x).card = 2 ∨ (I x).card = 3)
    (hCompat : ∀ x y, rootAdjacent I x y →
      (I x).card = (I y).card ∧ ((I x).card = 3 → mark x ≠ mark y))
    (f : L → V) (hf : ∀ i, f i ≠ 0)
    (hRank : finrank F (labelSpan (F := F) f Finset.univ) = 4)
    (hTwo : ∀ x, (I x).card = 2 → finrank F (labelSpan (F := F) f (I x)) = 1)
    (hThreeTrue : ∀ x, (I x).card = 3 → mark x = true → finrank F (labelSpan (F := F) f (I x)) = 1)
    (hThreeFalse : ∀ x, (I x).card = 3 → mark x = false → finrank F (labelSpan (F := F) f (I x)) ≤ 2) :
    ∀ x, (I x).card = 2 := by
  classical
  let P := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = true
  let Q := Finset.univ.filter fun x => (I x).card = 3 ∧ mark x = false
  let U := Finset.univ.filter fun x => (I x).card = 2
  let S := P.biUnion I
  let T := U.biUnion I
  obtain ⟨hNP,hNQ,hEq,hPmax,hTotal⟩ :=
    small_root_three_color_counts I hL hRoots hSimple mark hSizes hCompat
  change P.card = Q.card at hEq
  change P.card ≤ 4 at hPmax
  change 2 * U.card + 6 * P.card = 24 at hTotal
  have hDegree (x : R) : (Finset.univ.filter (rootAdjacent I x)).card = (I x).card :=
    simple_root_neighbor_card I hRoots hSimple x
  have hNonempty (x : R) : (I x).Nonempty := by
    have h := hSizes x
    exact Finset.card_pos.mp (by omega)
  have hCover : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨x,y,hxy,hxySet⟩ := Finset.card_eq_two.mp (hRoots i)
    have hx : i ∈ I x := by
      have h : x ∈ Finset.univ.filter fun v => i ∈ I v := by rw [hxySet]; simp
      exact (Finset.mem_filter.mp h).2
    have hy : i ∈ I y := by
      have h : y ∈ Finset.univ.filter fun v => i ∈ I v := by rw [hxySet]; simp
      exact (Finset.mem_filter.mp h).2
    rcases hSizes x with h | h
    · exact Finset.mem_union_right S (Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hx⟩)
    · cases hM : mark x
      · have hCompat' := hCompat x y ⟨hxy,⟨i,Finset.mem_inter.mpr ⟨hx,hy⟩⟩⟩
        have hY : mark y = true := by
          have hNe := hCompat'.2 h
          rw [hM] at hNe
          simpa using hNe.symm
        exact Finset.mem_union_left T (Finset.mem_biUnion.mpr
          ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCompat'.1.symm.trans h,hY⟩,hy⟩)
      · exact Finset.mem_union_left T (Finset.mem_biUnion.mpr
          ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hM⟩,hx⟩)
  suffices hEmpty : P.card = 0 by
    intro x
    rcases hSizes x with h | h
    · exact h
    · exfalso
      cases hM : mark x
      · have hx : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hM⟩
        have hp := Finset.card_pos.mpr ⟨x,hx⟩
        omega
      · have hx : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hM⟩
        have hp := Finset.card_pos.mpr ⟨x,hx⟩
        omega
  by_contra! hn
  have hPnon : P.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have hQnon : Q.Nonempty := Finset.card_pos.mp (hEq ▸ Finset.card_pos.mpr hPnon)
  obtain ⟨q,hq⟩ := hQnon
  have hPmin : 3 ≤ P.card := by
    have h := Finset.card_le_card (Finset.filter_subset (fun x => rootAdjacent I x q) P)
    exact (hNQ q hq) ▸ h
  have hS := gale_rank_on_cubic_color_labels_le_two I f hf P Q hNP hNQ hPmax hPnon hNonempty
    (fun p hp => hThreeTrue p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
    (fun q hq => hThreeFalse q (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2)
  have hT : finrank F (labelSpan (F := F) f T) ≤ 1 := by
    by_cases hU0 : U.card = 0
    · have he := Finset.card_eq_zero.mp hU0
      change finrank F (labelSpan (F := F) f (U.biUnion I)) ≤ 1
      rw [he,Finset.biUnion_empty,labelSpan,Finset.coe_empty,Set.image_empty,Submodule.span_empty,
        finrank_bot]
      decide
    · have hU3 : U.card = 3 := by omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      have hUadj (x y : R) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : rootAdjacent I x y := by
        let N := Finset.univ.filter (rootAdjacent I x)
        have hd : N.card = 2 := (hDegree x).trans (Finset.mem_filter.mp hx).2
        have hSub : N ⊆ U.erase x := by
          intro l hl
          have ha := (Finset.mem_filter.mp hl).2
          exact Finset.mem_erase.mpr ⟨ha.1.symm,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(hCompat x l ha).1.symm.trans (Finset.mem_filter.mp hx).2⟩⟩
        have hEq' : N = U.erase x := Finset.eq_of_subset_of_card_le hSub (by
          rw [Finset.card_erase_of_mem hx,hU3,hd])
        have hm : y ∈ N := hEq'.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
        exact (Finset.mem_filter.mp hm).2
      have hSub : labelSpan (F := F) f T ≤ labelSpan (F := F) f (I v) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
        by_cases h : x = v
        · exact Submodule.subset_span ⟨i,h ▸ hix,rfl⟩
        · obtain ⟨l,hl⟩ := (hUadj x v hx hv h).2
          have hX := gale_rank_one_span_of_row f (I x) l (hTwo x (Finset.mem_filter.mp hx).2)
            (Finset.mem_inter.mp hl).1 (hf l)
          have hV := gale_rank_one_span_of_row f (I v) l (hTwo v (Finset.mem_filter.mp hv).2)
            (Finset.mem_inter.mp hl).2 (hf l)
          rw [← hV,hX]
          exact Submodule.subset_span ⟨i,hix,rfl⟩
      exact (Submodule.finrank_mono hSub).trans_eq (hTwo v (Finset.mem_filter.mp hv).2)
  have hSpan : labelSpan (F := F) f (S ∪ T) = labelSpan (F := F) f S ⊔ labelSpan (F := F) f T := by
    rw [labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
    rfl
  have hST := Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (F := F) f S) (labelSpan (F := F) f T)
  rw [← hSpan,hCover,hRank] at hST
  change finrank F (labelSpan (F := F) f S) ≤ 2 at hS
  omega

theorem gale_triads_from_overlapping_pairs
    {F V₁ V₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (f : L → V₁) (g : L → V₂) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hF4 : ∀ A : Finset L, A.card = 4 → 2 ≤ finrank F (labelSpan (F := F) f A))
    (hPairs : ∀ i, ∃ A B : Finset L, ∃ k ∈ A ∩ B, i ∈ A ∪ B ∧ (A ∪ B).card = 3 ∧
      finrank F (labelSpan (F := F) f A) = 1 ∧ finrank F (labelSpan (F := F) f B) = 1 ∧
      finrank F (labelSpan (F := F) g A) = 1 ∧ finrank F (labelSpan (F := F) g B) = 1) :
    ∃ C : L → Finset L,
      (∀ i, i ∈ C i) ∧ (∀ i, (C i).card = 3) ∧
      (∀ i, finrank F (labelSpan (F := F) f (C i)) = 1 ∧
        finrank F (labelSpan (F := F) g (C i)) = 1) ∧
      ∀ i j, j ∈ C i → C j = C i := by
  classical
  let line (i : L) := Submodule.span F {f i}
  let C (i : L) := Finset.univ.filter fun j => line j = line i
  have hSelf (i : L) : i ∈ C i := by simp [C]
  have hEq (i j : L) (h : j ∈ C i) : C j = C i := by
    have he := (Finset.mem_filter.mp h).2
    simp only [C,he]
  have hSpan (i : L) : labelSpan (F := F) f (C i) = line i := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [← (Finset.mem_filter.mp hj).2]
      exact Submodule.mem_span_singleton_self _
    · apply Submodule.span_le.mpr
      intro w hw
      have h : w = f i := Set.mem_singleton_iff.mp hw
      rw [h]
      exact Submodule.subset_span ⟨i,hSelf i,rfl⟩
  have hF (i : L) : finrank F (labelSpan (F := F) f (C i)) = 1 := by
    rw [hSpan]
    exact finrank_span_singleton (hf i)
  have hTri (i : L) : (C i).card = 3 ∧ finrank F (labelSpan (F := F) g (C i)) = 1 := by
    obtain ⟨A,B,k,hk,hi,hAB,hFA,hFB,hGA,hGB⟩ := hPairs i
    have hFU := gale_rank_one_union_of_shared f A B hFA hFB k hk (hf k)
    have hGU := gale_rank_one_union_of_shared g A B hGA hGB k hk (hg k)
    have hSub : A ∪ B ⊆ C i := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (gale_rank_one_span_of_row f (A ∪ B) j hFU hj (hf j)).trans
          (gale_rank_one_span_of_row f (A ∪ B) i hFU hi (hf i)).symm⟩
    have hC := gale_rank_one_has_at_most_three (F := F) f hF4 (C i) (hF i)
    have hEq' : A ∪ B = C i := Finset.eq_of_subset_of_card_le hSub (by omega)
    rw [← hEq']
    exact ⟨hAB,hGU⟩
  exact ⟨C,hSelf,fun i => (hTri i).1,fun i => ⟨hF i,(hTri i).2⟩,hEq⟩

theorem gale_lines_of_double_roots_are_triads
    {F V₁ V₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (I : R → Finset L)
    (hRoots : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2)
    (hSimple : ∀ x y, x ≠ y → (I x ∩ I y).card ≤ 1)
    (hDegree : ∀ x, (I x).card = 2)
    (f : L → V₁) (g : L → V₂) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hF4 : ∀ A : Finset L, A.card = 4 → 2 ≤ finrank F (labelSpan (F := F) f A))
    (hRank : ∀ x, finrank F (labelSpan (F := F) f (I x)) = 1 ∧
      finrank F (labelSpan (F := F) g (I x)) = 1) :
    ∃ C : L → Finset L,
      (∀ i, i ∈ C i) ∧ (∀ i, (C i).card = 3) ∧
      (∀ i, finrank F (labelSpan (F := F) f (C i)) = 1 ∧
        finrank F (labelSpan (F := F) g (C i)) = 1) ∧
      ∀ i j, j ∈ C i → C j = C i := by
  classical
  apply gale_triads_from_overlapping_pairs (F := F) f g hf hg hF4
  intro i
  obtain ⟨x,y,hxy,hxySet⟩ := Finset.card_eq_two.mp (hRoots i)
  have hx : i ∈ I x := by
    have h : x ∈ Finset.univ.filter fun v => i ∈ I v := by rw [hxySet]; simp
    exact (Finset.mem_filter.mp h).2
  have hy : i ∈ I y := by
    have h : y ∈ Finset.univ.filter fun v => i ∈ I v := by rw [hxySet]; simp
    exact (Finset.mem_filter.mp h).2
  have hInter : i ∈ I x ∩ I y := Finset.mem_inter.mpr ⟨hx,hy⟩
  have hUnionCard : (I x ∪ I y).card = 3 := by
    have h := Finset.card_union_add_card_inter (I x) (I y)
    have hPos : 0 < (I x ∩ I y).card := Finset.card_pos.mpr ⟨i,hInter⟩
    have hLe := hSimple x y hxy
    rw [hDegree x,hDegree y] at h
    omega
  exact ⟨I x,I y,i,hInter,Finset.mem_union_left _ hx,hUnionCard,
    (hRank x).1,(hRank y).1,(hRank x).2,(hRank y).2⟩

theorem triad_classes_give_four_groups
    {F V₁ V₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (hL : Fintype.card L = 12) (f : L → V₁) (g : L → V₂)
    (C : L → Finset L) (hSelf : ∀ i, i ∈ C i) (hCard : ∀ i, (C i).card = 3)
    (hRank : ∀ i, finrank F (labelSpan (F := F) f (C i)) = 1 ∧
      finrank F (labelSpan (F := F) g (C i)) = 1)
    (hClass : ∀ i j, j ∈ C i → C j = C i) :
    ∃ D : Fin 4 → Finset L,
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      Finset.univ.biUnion D = Finset.univ ∧
      ∀ i, (D i).card = 3 ∧ finrank F (labelSpan (F := F) f (D i)) = 1 ∧
        finrank F (labelSpan (F := F) g (D i)) = 1 := by
  classical
  let P := Finset.univ.image C
  have hParts : (P : Set (Finset L)).PairwiseDisjoint id := by
    intro A hAP B hBP hAB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hAP
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hBP
    exact Finset.disjoint_left.mpr (fun k hki hkj => hAB ((hClass i k hki).symm.trans (hClass j k hkj)))
  have hCover : P.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_biUnion.mpr ⟨C i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hSelf i⟩
  have hSize (A : Finset L) (hA : A ∈ P) : A.card = 3 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact hCard i
  have hC := Finset.card_biUnion hParts
  rw [hCover,Finset.card_univ,hL] at hC
  change 12 = ∑ A ∈ P, A.card at hC
  rw [Finset.sum_congr rfl hSize,Finset.sum_const,Nat.nsmul_eq_mul] at hC
  have hP : P.card = 4 := by omega
  let e : Fin 4 ≃ P := (Finset.equivFinOfCardEq hP).symm
  refine ⟨fun i => (e i).1,fun i j h => ?_,?_,fun i => ?_⟩
  · exact hParts (e i).2 (e j).2 (fun he => h (e.injective (Subtype.ext he)))
  · rw [← hCover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨(e i).1,(e i).2,h⟩
    · intro hx
      obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨A,hA⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi.symm ▸ hxA⟩
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (e i).2
    change (e i).1.card = 3 ∧ finrank F (labelSpan (F := F) f (e i).1) = 1 ∧
      finrank F (labelSpan (F := F) g (e i).1) = 1
    rw [← hj]
    exact ⟨hCard j,hRank j⟩

end OctonionRank
