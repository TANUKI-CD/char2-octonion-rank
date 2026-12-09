import OctonionRank.LowerBound.SingularSixCircuitGaleFactor

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]
variable {ι κ τ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [Fintype η]

/-- The residue of the Gale comparison matrix along the line of the group `j`. -/
noncomputable def galeGroupResidue (g : ι → κ) (G : Matrix τ ι F) (Fm : Matrix ι η F) (j : κ) :
    Matrix τ η F :=
  fun t k => ∑ i ∈ labelGroup g j, G t i * Fm i k

/-- Reduction of a cleared entry modulo a group form: only the residue term survives. -/
theorem galeClearedMatrix_mod_group (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (G : Matrix τ ι F) (Fm : Matrix ι η F) (j : κ) (t : τ) (k : η) :
    ell j ∣ galeClearedMatrix g ell G Fm t k -
      MvPolynomial.C (galeGroupResidue g G Fm j t k) * ∏ j' ∈ Finset.univ.erase j, ell j' := by
  have hSplit : galeClearedMatrix g ell G Fm t k =
      (∑ i ∈ labelGroup g j, MvPolynomial.C (G t i * Fm i k) * ∏ j' ∈ Finset.univ.erase (g i), ell j') +
      ∑ i ∈ Finset.univ.filter (fun i => g i ≠ j),
        MvPolynomial.C (G t i * Fm i k) * ∏ j' ∈ Finset.univ.erase (g i), ell j' := by
    rw [galeClearedMatrix,labelGroup,Finset.sum_filter_add_sum_filter_not]
  have hFirst : (∑ i ∈ labelGroup g j, MvPolynomial.C (G t i * Fm i k) *
      ∏ j' ∈ Finset.univ.erase (g i), ell j') =
      MvPolynomial.C (galeGroupResidue g G Fm j t k) * ∏ j' ∈ Finset.univ.erase j, ell j' := by
    rw [galeGroupResidue,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [hSplit,hFirst,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i hi
  have hne : g i ≠ j := (Finset.mem_filter.mp hi).2
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm,
    Finset.mem_univ _⟩)) _

/-- A group whose residue vanishes contributes its form to the common factor `h`. -/
theorem group_form_dvd_common_factor (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (hPrime : ∀ j, Prime (ell j)) (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (h : MvPolynomial (Fin 3) F) (f : τ → MvPolynomial (Fin 3) F) (q : η → MvPolynomial (Fin 3) F)
    (hf : ∀ p, (∀ t, p ∣ f t) → IsUnit p) (hq : ∀ p, (∀ k, p ∣ q k) → IsUnit p)
    (hEq : ∀ t k, galeClearedMatrix g ell G Fm t k = h * f t * q k)
    (j : κ) (hRes : galeGroupResidue g G Fm j = 0) : ell j ∣ h := by
  have hDvd (t : τ) (k : η) : ell j ∣ h * f t * q k := by
    have := galeClearedMatrix_mod_group g ell G Fm j t k
    rw [show galeGroupResidue g G Fm j t k = 0 from congrFun (congrFun hRes t) k,map_zero,zero_mul,
      sub_zero,hEq] at this
    exact this
  obtain ⟨t,ht⟩ : ∃ t, ¬ ell j ∣ f t := by
    by_contra hc; push_neg at hc
    exact (hPrime j).not_unit (hf _ hc)
  obtain ⟨k,hk⟩ : ∃ k, ¬ ell j ∣ q k := by
    by_contra hc; push_neg at hc
    exact (hPrime j).not_unit (hq _ hc)
  have h1 := hDvd t k
  rcases (hPrime j).dvd_or_dvd h1 with h2 | h2
  · rcases (hPrime j).dvd_or_dvd h2 with h3 | h3
    · exact h3
    · exact absurd h3 ht
  · exact absurd h2 hk

/-- Product of distinct prime forms dividing `h`. -/
theorem prod_group_forms_dvd (ell : κ → MvPolynomial (Fin 3) F) (hPrime : ∀ j, Prime (ell j))
    (hDistinct : ∀ i j, i ≠ j → ¬ ell i ∣ ell j) (h : MvPolynomial (Fin 3) F) (s : Finset κ)
    (hs : ∀ j ∈ s, ell j ∣ h) : (∏ j ∈ s, ell j) ∣ h := by
  induction s using Finset.induction_on generalizing h with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨r,hr⟩ := hs a (Finset.mem_insert_self _ _)
    have hr' : ∀ j ∈ s, ell j ∣ r := by
      intro j hj
      have hjh := hs j (Finset.mem_insert_of_mem hj)
      rw [hr] at hjh
      rcases (hPrime j).dvd_or_dvd hjh with h1 | h1
      · exact absurd h1 (hDistinct j a (fun e => ha (e ▸ hj)))
      · exact h1
    rw [hr]
    exact mul_dvd_mul_left _ (ih r hr')

/-- The Gale defect of a group on the `G` side. -/
noncomputable def galeGroupLossG (g : ι → κ) (G : Matrix τ ι F) (j : κ) : ℕ :=
  finrank F (LinearMap.ker (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin)

/-- The rank of the restricted relation vectors on a group. -/
noncomputable def galeGroupRankF (g : ι → κ) (Fm : Matrix ι η F) (j : κ) : ℕ :=
  finrank F (LinearMap.range (Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id).mulVecLin)

/-- If every `G`-relation supported on the group is a restriction of a vector in the range of
`Fm`, then the `G`-defect is at most the restricted `F`-rank, with equality forcing a zero residue. -/
theorem galeGroup_residue_rank (g : ι → κ) (G : Matrix τ ι F) (Fm : Matrix ι η F) (j : κ)
    (hIncl : LinearMap.ker (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin ≤
      LinearMap.range (Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id).mulVecLin) :
    galeGroupLossG g G j ≤ galeGroupRankF g Fm j ∧
      (galeGroupRankF g Fm j ≤ galeGroupLossG g G j → galeGroupResidue g G Fm j = 0) := by
  refine ⟨Submodule.finrank_mono hIncl,fun hle => ?_⟩
  have hEqS := Submodule.eq_of_le_of_finrank_le hIncl hle
  funext t k
  have hmem : (Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id).mulVec (Pi.single k 1) ∈
      LinearMap.ker (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin := by
    rw [hEqS]; exact ⟨_,rfl⟩
  have h0 := congrFun (show (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVec
    ((Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id).mulVec (Pi.single k 1)) = 0 from hmem) t
  simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id,Pi.single_apply,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply] at h0
  change ∑ i ∈ labelGroup g j, G t i * Fm i k = 0
  rw [← h0,← Finset.sum_coe_sort (labelGroup g j)]

end OctonionRank
