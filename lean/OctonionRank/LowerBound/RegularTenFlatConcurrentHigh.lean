import OctonionRank.LowerBound.RegularTenFlatConcurrent

/-! The full-rank concurrent case for dependent dyads. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Three independent vectors among a spanning family of `F³`. -/
theorem exists_three_independent {ι : Type*} (v : ι → Fin 3 → F)
    (h : finrank F (Submodule.span F (Set.range v)) = 3) :
    ∃ a b c : ι, LinearIndependent F ![v a, v b, v c] := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
    by_contra! h0
    have : Submodule.span F (Set.range v) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact h0 i
    rw [this, finrank_bot] at h; omega
  obtain ⟨b, hb⟩ : ∃ b, v b ∉ Submodule.span F (Set.range ![v c]) := by
    by_contra! h0
    have hle : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range ![v c]) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h0 i
    have := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := F) (b := ![v c]))
    simp at this; omega
  obtain ⟨a, ha⟩ : ∃ a, v a ∉ Submodule.span F (Set.range ![v b, v c]) := by
    by_contra! h0
    have hle : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range ![v b, v c]) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h0 i
    have := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := F) (b := ![v b, v c]))
    simp at this; omega
  refine ⟨a, b, c, ?_⟩
  refine LinearIndependent.finCons (LinearIndependent.finCons ?_ hb) ha
  rw [linearIndependent_unique_iff]
  exact hc

namespace RegularSide

variable (s : RegularSide F)

/-- With a three-dimensional polar span, a combination of dyads with zero polar part is
alternating. -/
theorem mem_alt_of_three [CharP F 2] (hrel : ¬ LinearIndependent F s.dyad)
    (h3 : finrank F s.polarSpan = 3) {M : Matrix (Fin 4) (Fin 4) F} (hM : M ∈ s.dyadSpan)
    (hp : polarPart M = 0) : M ∈ altSubmodule F := by
  by_contra hnot
  let K := altSubmodule F ⊔ Submodule.span F {M}
  have hKdim : finrank F K = 7 := by
    rw [Submodule.finrank_sup_span_singleton hnot, finrank_altSubmodule]
  have hK : K ≤ s.dyadSpan := sup_le s.alt_le_dyadSpan
    (Submodule.span_le.mpr (by rintro _ rfl; exact hM))
  have hpK : ∀ N ∈ K, polarPart N = 0 := by
    intro N hN
    have : K ≤ LinearMap.ker (polarPart (F := F)) := sup_le (fun N hN => polarPart_alt hN)
      (Submodule.span_le.mpr (by rintro _ rfl; exact hp))
    exact this hN
  have h1 := s.finrank_polarSpan_add
  have h2 := s.finrank_le_polarKer K hK hpK
  have h4 := s.finrank_dyadSpan_le_nine hrel
  omega

/-- In the full-rank concurrent case the projected diagonal is a linear function of the
first-row vector. -/
theorem conc_diag_linear [CharP F 2] (hrel : ¬ LinearIndependent F s.dyad)
    (hpol : ∀ t, polarPart (s.dyad t) = firstRowAlt (s.concLine t))
    (h3 : finrank F s.polarSpan = 3) :
    ∃ G : Matrix (Fin 3) (Fin 3) F, ∀ t, G.mulVec (s.concLine t) = s.concDiag t := by
  classical
  have hspan3 : finrank F (Submodule.span F (Set.range s.concLine)) = 3 := by
    rw [← s.finrank_polarSpan_firstRow hpol, h3]
  obtain ⟨a, b, c, hind⟩ := exists_three_independent s.concLine hspan3
  let T : Fin 3 → Fin 10 := ![a, b, c]
  let L : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i k => s.concLine (T k) i
  have hLcol : L.col = fun k => s.concLine (T k) := by
    funext k i; fin_cases k <;> rfl
  have hL : IsUnit L := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, hLcol]
    convert hind using 1
    funext k; fin_cases k <;> rfl
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  let Gm : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i k => s.concDiag (T k) i
  refine ⟨Gm * L⁻¹, fun t => ?_⟩
  let c : Fin 3 → F := L⁻¹.mulVec (s.concLine t)
  have hc : L.mulVec c = s.concLine t := by
    simp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mulVec]
  have hcomb : ∑ k, c k • s.concLine (T k) = s.concLine t := by
    rw [← hc]
    funext i
    simp [Matrix.mulVec, dotProduct, L, Finset.sum_apply, mul_comm]
  let M : Matrix (Fin 4) (Fin 4) F := s.dyad t - ∑ k, c k • s.dyad (T k)
  have hM : M ∈ s.dyadSpan := Submodule.sub_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨T k, rfl⟩))
  have hpM : polarPart M = 0 := by
    have e : polarPart M = firstRowAltLin (s.concLine t - ∑ k, c k • s.concLine (T k)) := by
      simp only [M, map_sub, map_sum, map_smul]
      rw [hpol]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hpol]; rfl
    rw [e, hcomb, sub_self, map_zero]
  have hAlt := s.mem_alt_of_three hrel h3 hM hpM
  rw [← Matrix.mulVec_mulVec]
  change Gm.mulVec c = s.concDiag t
  funext i
  have hdiag := hAlt.1 i.succ
  simp only [M, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
  simp only [Matrix.mulVec, dotProduct, Gm, Matrix.of_apply]
  change ∑ k, s.concDiag (T k) i * c k = s.x t i.succ * s.y t i.succ
  have : s.x t i.succ * s.y t i.succ = ∑ k, c k * (s.x (T k) i.succ * s.y (T k) i.succ) := by
    simp only [dyad] at hdiag
    linear_combination hdiag
  rw [this]
  exact Finset.sum_congr rfl fun k _ => by simp only [concDiag]; ring

/-- A singular linear relation between diagonal and first row gives a cross pair. -/
theorem conc_singular_false [CharP F 2] [IsAlgClosed F]
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (G : Matrix (Fin 3) (Fin 3) F) (hG : ∀ t, G.mulVec (s.concLine t) = s.concDiag t)
    (hdet : G.det = 0) : False := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨ν, hν, hνG⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hνd (t : Fin 10) : ∑ i, ν i * s.concDiag t i = 0 := by
    rw [← hG t]
    have := Matrix.dotProduct_mulVec ν G (s.concLine t)
    rw [hνG, zero_dotProduct] at this
    exact this
  let r : Fin 3 → F := fun i =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (ν i) (by norm_num : 0 < 2))
  have hr (i : Fin 3) : r i ^ 2 = ν i :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ν i) (by norm_num : 0 < 2))
  obtain ⟨i0, hi0⟩ : ∃ i, r i ≠ 0 := by
    by_contra! h0
    apply hν
    funext i
    simp [← hr i, h0 i]
  have hEx : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := by decide
  obtain ⟨j0, hj0⟩ := hEx i0
  let l : Vec 4 F := ![0, r 0, r 1, r 2]
  let m : Vec 4 F := Pi.single j0.succ 1
  have hlm : PairIndependent l m := by
    refine ⟨i0.succ, j0.succ, ?_⟩
    have hne : i0.succ ≠ j0.succ := fun e => hj0 (Fin.succ_injective _ e).symm
    fin_cases i0 <;> fin_cases j0 <;> simp_all [l, m, Pi.single_apply]
  apply s.cross_pair_false hlm
  intro t
  have hlx : dot l (s.x t) = ∑ i, r i * s.x t i.succ := by
    simp [dot, Fin.sum_univ_four, Fin.sum_univ_three, l]
  have hly : ∑ i, r i * s.y t i.succ = ∑ i, r i * s.y t i.succ := rfl
  have hmy : dot m (s.y t) = s.y t j0.succ := by
    simp [dot, m, Pi.single_apply]
  rw [hlx, hmy]
  have hprod : (∑ i, r i * s.x t i.succ) * (∑ i, r i * s.y t i.succ) = 0 := by
    rw [← hνd t]
    simp only [Fin.sum_univ_three, concDiag, ← hr]
    have p01 := hproj t 0 1; have p02 := hproj t 0 2; have p12 := hproj t 1 2
    linear_combination r 0 * r 1 * p01 + r 0 * r 2 * p02 + r 1 * r 2 * p12 +
      (r 0 * r 1 * s.x t (Fin.succ 1) * s.y t (Fin.succ 0) +
        r 0 * r 2 * s.x t (Fin.succ 2) * s.y t (Fin.succ 0) +
        r 1 * r 2 * s.x t (Fin.succ 2) * s.y t (Fin.succ 1)) * h2
  rcases mul_eq_zero.mp hprod with h | h
  · rw [h, zero_mul]
  · have : s.y t j0.succ * (∑ i, r i * s.x t i.succ) =
        s.x t j0.succ * (∑ i, r i * s.y t i.succ) := by
      simp only [Fin.sum_univ_three]
      have q0 := hproj t 0 j0; have q1 := hproj t 1 j0; have q2 := hproj t 2 j0
      linear_combination r 0 * q0 + r 1 * q1 + r 2 * q2
    rw [h, mul_zero] at this
    rcases mul_eq_zero.mp this with h' | h'
    · rw [h', mul_zero]
    · rw [h', zero_mul]

end RegularSide

end OctonionRank
