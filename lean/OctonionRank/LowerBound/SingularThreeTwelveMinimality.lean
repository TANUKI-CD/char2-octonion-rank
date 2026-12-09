import OctonionRank.LowerBound.SubspaceSupport

/-! Minimality of a restricted decomposition. If a first-input restriction has a radical in the
second input or in the output, a label active on the restriction whose opposing factor does not
vanish on that radical can be removed by a projection. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {m n k p r : ℕ}

theorem stt_eval_sum_smul (T : Tensor m n k F) (d : Decomposition T r) (x : Vec m F) (y : Vec n F) :
    eval T x y = ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t := by
  rw [d.eval_eq]
  funext o
  simp [Finset.sum_apply]

theorem stt_eval_sub_smul_right (T : Tensor m n k F) (x : Vec m F) (y z : Vec n F) (s : F) :
    eval T x (y - s • z) = eval T x y - s • eval T x z := by
  funext o
  simp only [eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem stt_dot_sub_smul (a b x : Vec m F) (s : F) : dot (a - s • b) x = dot a x - s * dot b x := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem stt_dot_sub_smul_right (a x y : Vec m F) (s : F) : dot a (x - s • y) = dot a x - s * dot a y := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem stt_dot_restrict_a (T : Tensor m n k F) (d : Decomposition T r) (A : Matrix (Fin m) (Fin p) F)
    (t : Fin r) (x : Vec p F) : dot ((d.restrict A).a t) x = dot (d.a t) (A.mulVec x) := by
  simp only [dot, Decomposition.restrict, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A sum of pure tensors indexed by a subset of labels bounds the rank by the subset size. -/
theorem stt_tensorRank_le_of_eval_subset (T : Tensor m n k F) (S : Finset (Fin r))
    (a : Fin r → Vec m F) (b : Fin r → Vec n F) (c : Fin r → Vec k F)
    (h : ∀ x y, eval T x y = ∑ t ∈ S, (dot (a t) x * dot (b t) y) • c t) :
    tensorRank T ≤ S.card := by
  classical
  refine tensorRank_le (Decomposition.ofEval (fun s => a (S.equivFin.symm s))
    (fun s => b (S.equivFin.symm s)) (fun s => c (S.equivFin.symm s)) ?_)
  intro x y
  rw [h x y]
  funext o
  rw [Finset.sum_apply]
  rw [← Equiv.sum_comp S.equivFin]
  simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort S (fun t : Fin r => dot (a t) x * dot (b t) y * c t o)]

theorem stt_dot_eq_zero_of_not_mem_subspaceSupport (v : Fin r → Vec m F) (A : Matrix (Fin m) (Fin p) F)
    (t : Fin r) (ht : t ∉ subspaceSupport v A.mulVecLin.range) (x : Vec p F) :
    dot (v t) (A.mulVec x) = 0 := by
  by_contra hne
  exact ht ((mem_subspaceSupport _ _ _).mpr ⟨A.mulVec x, ⟨x, rfl⟩, hne⟩)

/-- (L*) for a second-input radical: an active label not vanishing on the radical can be removed. -/
theorem restrict_rank_succ_le_of_second_radical (T : Tensor m n k F) (d : Decomposition T r)
    (A : Matrix (Fin m) (Fin p) F) (y0 : Vec n F) (hy0 : ∀ x, eval T (A.mulVec x) y0 = 0)
    (i : Fin r) (hi : i ∈ subspaceSupport d.a A.mulVecLin.range) (hb : dot (d.b i) y0 ≠ 0) :
    tensorRank (restrictTensor T A) + 1 ≤ (subspaceSupport d.a A.mulVecLin.range).card := by
  classical
  set L := subspaceSupport d.a A.mulVecLin.range
  let b' (t : Fin r) : Vec n F := d.b t - (dot (d.b t) y0 / dot (d.b i) y0) • d.b i
  have hS := stt_tensorRank_le_of_eval_subset (restrictTensor T A) (L.erase i) (d.restrict A).a b' d.c (by
    intro x y
    rw [eval_restrictTensor]
    set s := dot (d.b i) y / dot (d.b i) y0
    have hy : eval T (A.mulVec x) y = eval T (A.mulVec x) (y - s • y0) := by
      rw [stt_eval_sub_smul_right, hy0, smul_zero, sub_zero]
    rw [hy, stt_eval_sum_smul T d]
    have hterm (t : Fin r) : dot (d.b t) (y - s • y0) = dot (b' t) y := by
      simp only [b', stt_dot_sub_smul, stt_dot_sub_smul_right, s]
      field_simp
    simp only [hterm, stt_dot_restrict_a]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    by_cases hti : t = i
    · subst hti
      have : dot (b' t) y = 0 := by
        simp only [b', stt_dot_sub_smul]
        field_simp
        try ring
      rw [this, mul_zero, zero_smul]
    · have htL : t ∉ L := fun h => ht (Finset.mem_erase.mpr ⟨hti, h⟩)
      rw [stt_dot_eq_zero_of_not_mem_subspaceSupport d.a A t htL x, zero_mul, zero_smul])
  rw [Finset.card_erase_of_mem hi] at hS
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- (L*) for an output radical: an active label whose output factor is not killed by the radical
covector can be removed. -/
theorem restrict_rank_succ_le_of_output_radical (T : Tensor m n k F) (d : Decomposition T r)
    (A : Matrix (Fin m) (Fin p) F) (z0 : Vec k F)
    (hz0 : ∀ x y, dot z0 (eval T (A.mulVec x) y) = 0)
    (i : Fin r) (hi : i ∈ subspaceSupport d.a A.mulVecLin.range) (hc : dot z0 (d.c i) ≠ 0) :
    tensorRank (restrictTensor T A) + 1 ≤ (subspaceSupport d.a A.mulVecLin.range).card := by
  classical
  set L := subspaceSupport d.a A.mulVecLin.range
  let c' (t : Fin r) : Vec k F := d.c t - (dot z0 (d.c t) / dot z0 (d.c i)) • d.c i
  have hS := stt_tensorRank_le_of_eval_subset (restrictTensor T A) (L.erase i) (d.restrict A).a d.b c' (by
    intro x y
    rw [eval_restrictTensor, stt_eval_sum_smul T d]
    have hzero := hz0 x y
    rw [stt_eval_sum_smul T d] at hzero
    have hdot : dot z0 (∑ t, (dot (d.a t) (A.mulVec x) * dot (d.b t) y) • d.c t) =
        ∑ t, dot (d.a t) (A.mulVec x) * dot (d.b t) y * dot z0 (d.c t) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [hdot] at hzero
    have hsplit : ∑ t, (dot (d.a t) (A.mulVec x) * dot (d.b t) y) • d.c t =
        ∑ t, (dot (d.a t) (A.mulVec x) * dot (d.b t) y) • c' t +
          ((∑ t, dot (d.a t) (A.mulVec x) * dot (d.b t) y * dot z0 (d.c t)) / dot z0 (d.c i)) •
            d.c i := by
      have h1 : ∑ t, (dot (d.a t) (A.mulVec x) * dot (d.b t) y) • c' t =
          ∑ t, (dot (d.a t) (A.mulVec x) * dot (d.b t) y) • d.c t -
            ∑ t, ((dot (d.a t) (A.mulVec x) * dot (d.b t) y * dot z0 (d.c t)) * (dot z0 (d.c i))⁻¹) •
              d.c i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        simp only [c', smul_sub, smul_smul, div_eq_mul_inv]
        congr 2
        ring
      rw [h1, ← Finset.sum_smul, ← Finset.sum_mul, ← div_eq_mul_inv, sub_add_cancel]
    rw [hsplit, hzero, zero_div, zero_smul, add_zero]
    simp only [stt_dot_restrict_a]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    by_cases hti : t = i
    · subst hti
      have : c' t = 0 := by
        simp only [c']
        rw [div_self hc, one_smul, sub_self]
      rw [this, smul_zero]
    · have htL : t ∉ L := fun h => ht (Finset.mem_erase.mpr ⟨hti, h⟩)
      rw [stt_dot_eq_zero_of_not_mem_subspaceSupport d.a A t htL x, zero_mul, zero_smul])
  rw [Finset.card_erase_of_mem hi] at hS
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

end OctonionRank
