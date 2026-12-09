import OctonionRank.LowerBound.ConicRootTriads

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem labelSpan_biUnion_finrank_le {ι κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (u : κ → V) (S : Finset ι) (A : ι → Finset κ) :
    finrank F (labelSpan (F := F) u (S.biUnion A)) ≤
      ∑ i ∈ S, finrank F (labelSpan (F := F) u (A i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty,Finset.sum_empty,labelSpan,Finset.coe_empty,Set.image_empty,
      Submodule.span_empty,finrank_bot]
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    have he : labelSpan (F := F) u (A i ∪ S.biUnion A) =
        labelSpan (F := F) u (A i) ⊔ labelSpan (F := F) u (S.biUnion A) := by
      rw [labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
      rfl
    rw [he]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (F := F) u (A i))
      (labelSpan (F := F) u (S.biUnion A))
    omega

theorem triad_partition_opposing_column_ranks
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (z : Vec 8 F) (hz : zornNorm z ≠ 0) (hEzero : ∀ i ∈ E, dot (d.a i) z = 0)
    (D : Fin 4 → Finset ↥(Finset.univ \ E))
    (hDis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hCover : Finset.univ.biUnion D = Finset.univ)
    (hCard : ∀ i, (D i).card = 3)
    (hRank : ∀ i,
      finrank F (labelSpan (F := F) (conicInputGaleRow d (Finset.univ \ E)) (D i)) = 1 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d (Finset.univ \ E)) (D i)) = 1) :
    let L := Finset.univ \ E
    ∀ i, finrank F (labelSpan (F := F) (fun j : L => d.b j.1) (D i)) ≤ 2 ∧
      finrank F (labelSpan (F := F) (fun j : L => d.c j.1) (D i)) ≤ 2 := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let G := conicInputGaleRow d L
  let H := conicOutputGaleRow d L
  have hL : L.card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  intro i
  let A := Finset.univ \ D i
  have hA : A.card = 9 := by
    change (Finset.univ \ D i).card = 9
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (D i)),Finset.card_univ,Fintype.card_coe,hL,hCard]
  have hUnion : (Finset.univ.erase i).biUnion D = A := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,hj⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi =>
        Finset.disjoint_left.mp (hDis k i (Finset.mem_erase.mp hk).1) hj hi⟩
    · intro hj
      have hj' : j ∈ Finset.univ.biUnion D := hCover.symm ▸ (Finset.mem_sdiff.mp hj).1
      obtain ⟨k,hk,hj'⟩ := Finset.mem_biUnion.mp hj'
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hj'),hk⟩,hj'⟩
  have hEmpty : Finset.univ \ A = D i := by
    change Finset.univ \ (Finset.univ \ D i) = D i
    ext j
    simp
  have hG := labelSpan_biUnion_finrank_le (F := F) G (Finset.univ.erase i) D
  have hH := labelSpan_biUnion_finrank_le (F := F) H (Finset.univ.erase i) D
  change (∀ k, finrank F (labelSpan (F := F) G (D k)) = 1 ∧
      finrank F (labelSpan (F := F) H (D k)) = 1) at hRank
  rw [hUnion,Finset.sum_congr rfl (fun j _ => (hRank j).1),Finset.sum_const,Nat.nsmul_eq_mul,
    mul_one,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hG
  rw [hUnion,Finset.sum_congr rfl (fun j _ => (hRank j).2),Finset.sum_const,Nat.nsmul_eq_mul,
    mul_one,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hH
  have hB := conic_input_gale_rank_after_cut d L (conic_term_input_injective d E z hz hEzero) A
  have hC := conic_output_gale_rank_after_cut d L (conic_term_output_surjective d E z hz hEzero) A
  rw [hEmpty,hA] at hB hC
  change finrank F (labelSpan (F := F) (fun j : L => d.b j.1) (D i)) + 9 =
    8 + finrank F (labelSpan (F := F) G A) at hB
  change finrank F (labelSpan (F := F) (fun j : L => d.c j.1) (D i)) + 9 =
    8 + finrank F (labelSpan (F := F) H A) at hC
  change finrank F (labelSpan (F := F) (fun j : L => d.b j.1) (D i)) ≤ 2 ∧
    finrank F (labelSpan (F := F) (fun j : L => d.c j.1) (D i)) ≤ 2
  exact ⟨by omega,by omega⟩

end OctonionRank
