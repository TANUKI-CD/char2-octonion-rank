import OctonionRank.LowerBound.LabelRootPartition

namespace OctonionRank

open Module

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def rootPairClass (A B : Finset ι) (root : ι → κ) (i : ι) : κ ⊕ Bool :=
  if i ∈ A then .inr false else if i ∈ B then .inr true else .inl (root i)

def rootPair (D A B : Finset ι) (root : ι → κ) (i : ι) : Finset ι :=
  D.filter (fun j => rootPairClass A B root j = rootPairClass A B root i)

theorem root_pair_computation
    (E A B : Finset ι) (root : ι → κ) (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (i : ι) :
    let D := (E ∪ A) ∪ B
    (i ∈ A → rootPair D A B root i = A) ∧ (i ∈ B → rootPair D A B root i = B) ∧
      (i ∈ E → rootPair D A B root i = E.filter (fun j => root j = root i)) := by
  classical
  dsimp only
  constructor
  · intro hi
    ext j
    by_cases hjA : j ∈ A
    · simp [rootPair,rootPairClass,hi,hjA]
    · by_cases hjB : j ∈ B <;> simp [rootPair,rootPairClass,hi,hjA,hjB]
  constructor
  · intro hi
    have hiA : i ∉ A := Finset.disjoint_left.mp hAB.symm hi
    ext j
    by_cases hjA : j ∈ A
    · have hjB : j ∉ B := Finset.disjoint_left.mp hAB hjA
      simp [rootPair,rootPairClass,hiA,hi,hjA,hjB]
    · by_cases hjB : j ∈ B <;> simp [rootPair,rootPairClass,hiA,hi,hjA,hjB]
  · intro hi
    have hiA : i ∉ A := Finset.disjoint_left.mp hEA hi
    have hiB : i ∉ B := Finset.disjoint_left.mp hEB hi
    ext j
    by_cases hjA : j ∈ A
    · have hjE : j ∉ E := Finset.disjoint_left.mp hEA.symm hjA
      simp [rootPair,rootPairClass,hiA,hiB,hjA,hjE]
    · by_cases hjB : j ∈ B
      · have hjE : j ∉ E := Finset.disjoint_left.mp hEB.symm hjB
        simp [rootPair,rootPairClass,hiA,hiB,hjA,hjB,hjE]
      · simp [rootPair,rootPairClass,hiA,hiB,hjA,hjB]

theorem root_pair_contains_label (D A B : Finset ι) (root : ι → κ) (i : ι) (hi : i ∈ D) :
    i ∈ rootPair D A B root i := Finset.mem_filter.mpr ⟨hi,rfl⟩

theorem root_pair_disjoint_of_different_class (D A B : Finset ι) (root : ι → κ) (i j : ι)
    (h : rootPairClass A B root i ≠ rootPairClass A B root j) :
    Disjoint (rootPair D A B root i) (rootPair D A B root j) := by
  apply Finset.disjoint_left.mpr
  intro k hi hj
  exact h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem rank_six_pair_cut_matches_root_pair
    (v : ι → V) (D A B : Finset ι) (root : ι → κ) (hD : D.card = 10)
    (hPair : ∀ i ∈ D, (rootPair D A B root i).card = 2)
    (hRank : ∀ i ∈ D, finrank F (labelSpan (F := F) v (D \ rootPair D A B root i)) = 6)
    (hErase : ∀ i ∈ D, finrank F (labelSpan (F := F) v (D.erase i)) = 7)
    (hFive : ∀ S ⊆ D, S.card = 5 → 5 ≤ finrank F (labelSpan (F := F) v S))
    (J : Finset ι) (hJ : J.card = 2) (hSub : J ⊆ D)
    (hJrank : finrank F (labelSpan (F := F) v (D \ J)) = 6) :
    ∀ i ∈ J, J = rootPair D A B root i := by
  classical
  intro i hi
  obtain ⟨a,b,hab,hJ'⟩ := Finset.card_eq_two.mp hJ
  have ha : a ∈ J := by simp [hJ']
  have hb : b ∈ J := by simp [hJ']
  have haD := hSub ha
  have hbD := hSub hb
  have hSame : rootPairClass A B root a = rootPairClass A B root b := by
    by_contra h
    have hd := root_pair_disjoint_of_different_class D A B root a b h
    rw [hJ'] at hJrank
    exact rank_six_cut_pair_cannot_cross_disjoint_pairs v D (rootPair D A B root a) (rootPair D A B root b)
      a b hD (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
      (root_pair_contains_label D A B root a haD) (root_pair_contains_label D A B root b hbD)
      (hPair _ haD) (hPair _ hbD) (hErase _ haD) (hErase _ hbD) (hRank _ haD) (hRank _ hbD) hJrank hFive
  have hEq : J = rootPair D A B root a := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      rw [hJ'] at hk
      rcases Finset.mem_insert.mp hk with he | he
      · exact he.symm ▸ root_pair_contains_label D A B root a haD
      · obtain rfl := Finset.mem_singleton.mp he
        exact Finset.mem_filter.mpr ⟨hbD,hSame.symm⟩
    · rw [hJ,hPair _ haD]
  rw [hJ'] at hi
  rcases Finset.mem_insert.mp hi with he | he
  · exact he.symm ▸ hEq
  · obtain rfl := Finset.mem_singleton.mp he
    rwa [rootPair,hSame] at hEq

theorem root_pair_index_chart
    (D A B : Finset ι) (root : ι → κ) (hD : D.card = 10)
    (hPair : ∀ i ∈ D, (rootPair D A B root i).card = 2) :
    let I := D.image (rootPair D A B root)
    Fintype.card I = 5 ∧ ∃ e : I × Fin 2 ≃ D, ∀ i k, (e (i,k)).1 ∈ i.1 := by
  classical
  dsimp only
  let I := D.image (rootPair D A B root)
  have hSub (J : I) : J.1 ⊆ D := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp J.2
    rw [← he]
    exact Finset.filter_subset _ _
  have hCard (J : I) : Fintype.card (↥J.1) = 2 := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp J.2
    rw [Fintype.card_coe,← he]
    exact hPair i hi
  let f : (Σ J : I, ↥J.1) → D := fun a => ⟨a.2.1,hSub a.1 a.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨P,i⟩ ⟨Q,j⟩ h
      have he : i.1 = j.1 := congrArg (fun i : D => i.1) h
      have hPQ : P = Q := by
        apply Subtype.ext
        obtain ⟨p,hp,hpEq⟩ := Finset.mem_image.mp P.2
        obtain ⟨q,hq,hqEq⟩ := Finset.mem_image.mp Q.2
        have hi : i.1 ∈ rootPair D A B root p := hpEq.symm ▸ i.2
        have hj : i.1 ∈ rootPair D A B root q := he.symm ▸ (hqEq.symm ▸ j.2)
        have hc : rootPairClass A B root p = rootPairClass A B root q :=
          (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
        rw [← hpEq,← hqEq,rootPair,rootPair,hc]
      subst Q
      exact congrArg (fun k : ↥P.1 => (⟨P,k⟩ : Σ J : I, ↥J.1)) (Subtype.ext he)
    · intro i
      let J : I := ⟨rootPair D A B root i.1,Finset.mem_image_of_mem _ i.2⟩
      exact ⟨⟨J,⟨i.1,root_pair_contains_label D A B root i.1 i.2⟩⟩,Subtype.ext rfl⟩
  let chart := Equiv.sigmaEquivProdOfEquiv (fun J : I => Fintype.equivFinOfCardEq (hCard J))
  let e := chart.symm.trans (Equiv.ofBijective f hf)
  have hSize := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe D,hD] at hSize
  change Fintype.card I = 5 ∧ ∃ e : I × Fin 2 ≃ D, ∀ i k, (e (i,k)).1 ∈ i.1
  refine ⟨by omega,e,?_⟩
  intro i k
  exact ((Fintype.equivFinOfCardEq (hCard i)).symm k).2

end OctonionRank
