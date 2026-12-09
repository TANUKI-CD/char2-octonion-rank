import OctonionRank.LowerBound.SingularSixCircuitGaleRankOne

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]
variable {ι κ τ η β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [Fintype η] [Fintype β] [Fintype γ]

/-- At a point off the group lines where the slice kernel has dimension less than `|η|`, some
entry of the cleared matrix is nonzero. -/
theorem galeClearedMatrix_exists_ne_zero (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hExact : LinearMap.range B.mulVecLin = LinearMap.ker G.mulVecLin)
    (hFm : LinearMap.range Fm.mulVecLin = LinearMap.ker C.mulVecLin)
    (hFmInj : Function.Injective Fm.mulVecLin)
    (x : Fin 3 → F) (hx : ∀ j, MvPolynomial.eval x (ell j) ≠ 0)
    (hKer : finrank F (LinearMap.ker (C.mulVecLin ∘ₗ
      (termDiagonal (fun i => MvPolynomial.eval x (ell (g i)))) ∘ₗ B.mulVecLin)) < Fintype.card η) :
    ∃ t k, galeClearedMatrix g ell G Fm t k ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  let w (i : ι) := MvPolynomial.eval x (ell (g i))
  have hw (i : ι) : w i ≠ 0 := hx (g i)
  let c := ∏ j, MvPolynomial.eval x (ell j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  let T : (β → F) →ₗ[F] (ι → F) := (termDiagonal w) ∘ₗ B.mulVecLin
  let S := LinearMap.ker (C.mulVecLin ∘ₗ T)
  -- every v gives a slice kernel vector
  have hEach (v : η → F) : ∃ y : S, T y.1 = Fm.mulVec v := by
    let u : ι → F := fun i => (w i)⁻¹ * Fm.mulVec v i
    have hGu : G.mulVec u = 0 := by
      funext s
      have hz := congrArg (MvPolynomial.eval x) (show ∑ k, galeClearedMatrix g ell G Fm s k *
          MvPolynomial.C (v k) = 0 by simp [hAll])
      simp only [map_sum,map_mul,galeClearedMatrix_eval,MvPolynomial.eval_C,map_zero] at hz
      have hProd (i : ι) : (∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j)) =
          c * (w i)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (hw i),mul_comm]
        exact Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.eval x (ell j))
          (Finset.mem_univ (g i))
      have : c * (G.mulVec u) s = 0 := by
        rw [← hz]
        simp only [Matrix.mulVec,dotProduct,u,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro k _
        rw [hProd]; ring
      simpa [hc] using this
    have hu : u ∈ LinearMap.range B.mulVecLin := by rw [hExact]; exact hGu
    obtain ⟨y,hy⟩ := hu
    have hTy : T y = Fm.mulVec v := by
      funext i
      change w i * B.mulVec y i = _
      have := congrFun hy i
      change B.mulVec y i = (w i)⁻¹ * Fm.mulVec v i at this
      rw [this,← mul_assoc,mul_inv_cancel₀ (hw i),one_mul]
    have hyS : y ∈ S := by
      change C.mulVec (T y) = 0
      rw [hTy]
      have h : Fm.mulVec v ∈ LinearMap.ker C.mulVecLin := by rw [← hFm]; exact ⟨v,rfl⟩
      exact h
    exact ⟨⟨y,hyS⟩,hTy⟩
  -- so `T` restricted to `S` maps onto the range of `Fm`, of dimension `|η|`
  have hFmInjOrNot : finrank F (LinearMap.range Fm.mulVecLin) ≤ finrank F S := by
    have hle : LinearMap.range Fm.mulVecLin ≤ LinearMap.range (T.domRestrict S) := by
      rintro _ ⟨v,rfl⟩
      obtain ⟨y,hy⟩ := hEach v
      exact ⟨y,hy⟩
    exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)
  rw [LinearMap.finrank_range_of_inj hFmInj,Module.finrank_fintype_fun_eq_card] at hFmInjOrNot
  exact lt_irrefl _ (lt_of_le_of_lt hFmInjOrNot hKer)

/-- Homogeneous primitive factorization of the cleared rank-one matrix. -/
theorem galeClearedMatrix_homogeneous_factorization [Infinite F]
    (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F) (hLin : ∀ j, (ell j).IsHomogeneous 1)
    (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hMinors : ∀ t t' k k', galeClearedMatrix g ell G Fm t k * galeClearedMatrix g ell G Fm t' k' =
      galeClearedMatrix g ell G Fm t k' * galeClearedMatrix g ell G Fm t' k)
    (hNZ : ∃ t k, galeClearedMatrix g ell G Fm t k ≠ 0) :
    ∃ (h : MvPolynomial (Fin 3) F) (f : τ → MvPolynomial (Fin 3) F) (q : η → MvPolynomial (Fin 3) F)
      (dh df dq : ℕ), h ≠ 0 ∧ h.IsHomogeneous dh ∧ (∀ t, (f t).IsHomogeneous df) ∧
      (∀ k, (q k).IsHomogeneous dq) ∧ (∀ p, (∀ t, p ∣ f t) → IsUnit p) ∧
      (∀ p, (∀ k, p ∣ q k) → IsUnit p) ∧ dh + df + dq = Fintype.card κ - 1 ∧
      ∀ t k, galeClearedMatrix g ell G Fm t k = h * f t * q k := by
  obtain ⟨h,f,q,hh,hf,hq,hEq⟩ := multivariate_rank_one_matrix_primitive_factors
    (galeClearedMatrix g ell G Fm) hNZ hMinors
  obtain ⟨t0,k0,h0⟩ := hNZ
  have hHom (t : τ) (k : η) := galeClearedMatrix_isHomogeneous g ell hLin G Fm t k
  rw [hEq] at h0
  have hf0 : f t0 ≠ 0 := fun hz => h0 (by rw [hz]; ring)
  have hq0 : q k0 ≠ 0 := fun hz => h0 (by rw [hz]; ring)
  have H0 := hHom t0 k0
  rw [hEq] at H0
  obtain ⟨hHf,hHq,hDeg⟩ := homogeneous_mul_factors (mul_ne_zero hh hf0) hq0 H0
  obtain ⟨hHh,hHf0,hDeg2⟩ := homogeneous_mul_factors hh hf0 hHf
  refine ⟨h,f,q,h.totalDegree,(f t0).totalDegree,(q k0).totalDegree,hh,hHh,?_,?_,hf,hq,?_,hEq⟩
  · intro t
    by_cases ht : f t = 0
    · rw [ht]; exact isHomogeneous_zero _ _ _
    · have H := hHom t k0
      rw [hEq,mul_comm h,mul_assoc] at H
      have hne : h * q k0 ≠ 0 := mul_ne_zero hh hq0
      obtain ⟨hA,hB,hC⟩ := homogeneous_mul_factors ht hne H
      have hT := totalDegree_mul_of_isDomain hh hq0
      have : (f t).totalDegree = (f t0).totalDegree := by omega
      rw [← this]; exact hA
  · intro k
    by_cases hk : q k = 0
    · rw [hk]; exact isHomogeneous_zero _ _ _
    · have H := hHom t0 k
      rw [hEq] at H
      obtain ⟨hA,hB,hC⟩ := homogeneous_mul_factors (mul_ne_zero hh hf0) hk H
      have hT := totalDegree_mul_of_isDomain hh hf0
      have : (q k).totalDegree = (q k0).totalDegree := by omega
      rw [← this]; exact hB
  · have hT := totalDegree_mul_of_isDomain hh hf0
    omega

end OctonionRank
