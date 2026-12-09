import OctonionRank.LowerBound.GradedGaleHilbert
import OctonionRank.LowerBound.PrimitiveRankOneFactors
import OctonionRank.LowerBound.HomogeneousInitialForms
import Mathlib.Algebra.MvPolynomial.Funext

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]
variable {ι κ τ η β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [Fintype η] [Fintype β] [Fintype γ]

/-- The Gale comparison matrix `G D⁻¹ F`, cleared by the product of the distinct group forms. -/
noncomputable def galeClearedMatrix (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (G : Matrix τ ι F) (Fm : Matrix ι η F) : Matrix τ η (MvPolynomial (Fin 3) F) :=
  fun t k => ∑ i, MvPolynomial.C (G t i * Fm i k) * ∏ j ∈ Finset.univ.erase (g i), ell j

/-- A matrix whose kernel has codimension at most one has vanishing two-by-two minors. -/
theorem minors_vanish_of_kernel_codim_le_one (M : Matrix τ η F)
    (h : Fintype.card η ≤ finrank F (LinearMap.ker M.mulVecLin) + 1) (t t' : τ) (k k' : η) :
    M t k * M t' k' = M t k' * M t' k := by
  by_contra hne
  let φ : (η → F) →ₗ[F] (Fin 2 → F) :=
    LinearMap.pi ![(LinearMap.proj t).comp M.mulVecLin,(LinearMap.proj t').comp M.mulVecLin]
  have hKer : LinearMap.ker M.mulVecLin ≤ LinearMap.ker φ := by
    intro v hv
    have hv' : M.mulVec v = 0 := hv
    apply LinearMap.mem_ker.mpr
    funext i
    fin_cases i <;> simp [φ,hv']
  have hRank := φ.finrank_range_add_finrank_ker
  have hMono := Submodule.finrank_mono hKer
  rw [Module.finrank_fintype_fun_eq_card] at hRank
  have hTwo : 2 ≤ finrank F (LinearMap.range φ) := by
    let u : Fin 2 → (Fin 2 → F) := ![φ (Pi.single k 1),φ (Pi.single k' 1)]
    have hu0 : u 0 = ![M t k,M t' k] := by
      funext i; fin_cases i <;> simp [u,φ,Matrix.mulVec_single]
    have hu1 : u 1 = ![M t k',M t' k'] := by
      funext i; fin_cases i <;> simp [u,φ,Matrix.mulVec_single]
    have hLI : LinearIndependent F u := by
      rw [LinearIndependent.pair_iff]
      intro s r hsr
      have hsr' : s • u 0 + r • u 1 = 0 := hsr
      rw [hu0,hu1] at hsr'
      have h0 := congrFun hsr' 0
      have h1 := congrFun hsr' 1
      simp at h0 h1
      have hdet : M t k * M t' k' - M t k' * M t' k ≠ 0 := sub_ne_zero.mpr hne
      constructor
      · have : s * (M t k * M t' k' - M t k' * M t' k) = 0 := by
          linear_combination M t' k' * h0 - M t k' * h1
        exact (mul_eq_zero.mp this).resolve_right hdet
      · have : r * (M t k * M t' k' - M t k' * M t' k) = 0 := by
          linear_combination M t k * h1 - M t' k * h0
        exact (mul_eq_zero.mp this).resolve_right hdet
    have hSub : Set.range u ⊆ LinearMap.range φ := by
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    have := finrank_span_eq_card hLI
    rw [Fintype.card_fin] at this
    calc 2 = finrank F (Submodule.span F (Set.range u)) := this.symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.mpr hSub)
  have hle : finrank F (LinearMap.range φ) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  omega

theorem galeClearedMatrix_eval (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (G : Matrix τ ι F) (Fm : Matrix ι η F) (x : Fin 3 → F) (t : τ) (k : η) :
    MvPolynomial.eval x (galeClearedMatrix g ell G Fm t k) =
      ∑ i, G t i * Fm i k * ∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j) := by
  simp [galeClearedMatrix,map_sum,map_prod]

/-- At a point off all group lines, the evaluated cleared matrix kills the image of the slice
kernel, hence has rank at most one. -/
theorem galeClearedMatrix_eval_minors (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hExact : LinearMap.range B.mulVecLin = LinearMap.ker G.mulVecLin)
    (hFm : LinearMap.range Fm.mulVecLin = LinearMap.ker C.mulVecLin)
    (hFmInj : Function.Injective Fm.mulVecLin) (hB : Function.Injective B.mulVecLin)
    (x : Fin 3 → F) (hx : ∀ j, MvPolynomial.eval x (ell j) ≠ 0)
    (hKer : Fintype.card η ≤ finrank F (LinearMap.ker (C.mulVecLin ∘ₗ
      (termDiagonal (fun i => MvPolynomial.eval x (ell (g i)))) ∘ₗ B.mulVecLin)) + 1)
    (t t' : τ) (k k' : η) :
    MvPolynomial.eval x (galeClearedMatrix g ell G Fm t k) * MvPolynomial.eval x (galeClearedMatrix g ell G Fm t' k') =
      MvPolynomial.eval x (galeClearedMatrix g ell G Fm t k') * MvPolynomial.eval x (galeClearedMatrix g ell G Fm t' k) := by
  let w (i : ι) := MvPolynomial.eval x (ell (g i))
  let M : Matrix τ η F := fun t k => MvPolynomial.eval x (galeClearedMatrix g ell G Fm t k)
  let T : (β → F) →ₗ[F] (ι → F) := (termDiagonal w) ∘ₗ B.mulVecLin
  let S := LinearMap.ker (C.mulVecLin ∘ₗ T)
  have hT : Function.Injective T := by
    intro y y' h
    apply hB
    funext i
    have := congrFun h i
    change w i * B.mulVec y i = w i * B.mulVec y' i at this
    exact mul_left_cancel₀ (hx (g i)) this
  have hRange (y : S) : T y.1 ∈ LinearMap.range Fm.mulVecLin := by
    rw [hFm]
    exact y.2
  let ψ : S →ₗ[F] (η → F) :=
    (LinearEquiv.ofInjective Fm.mulVecLin hFmInj).symm.toLinearMap ∘ₗ
      ((T.domRestrict S).codRestrict (LinearMap.range Fm.mulVecLin) hRange)
  have hψFm (y : S) : Fm.mulVec (ψ y) = T y.1 := by
    have h2 : (LinearEquiv.ofInjective Fm.mulVecLin hFmInj) (ψ y) =
        ⟨T y.1,hRange y⟩ := LinearEquiv.apply_symm_apply _ _
    exact congrArg Subtype.val h2
  have hψ : Function.Injective ψ := by
    intro y y' h
    apply Subtype.ext
    apply hT
    rw [← hψFm,← hψFm,h]
  have hImg (y : S) : ψ y ∈ LinearMap.ker M.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext s
    change ∑ k, M s k * ψ y k = 0
    have hG : B.mulVec y.1 ∈ LinearMap.ker G.mulVecLin := by
      rw [← hExact]; exact ⟨y.1,rfl⟩
    have hG' : G.mulVec (B.mulVec y.1) = 0 := hG
    have hFv (i : ι) : ∑ k, Fm i k * ψ y k = w i * B.mulVec y.1 i := by
      have := congrFun (hψFm y) i
      simpa [Matrix.mulVec,dotProduct,T,termDiagonal] using this
    have hProd (i : ι) : w i * ∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j) =
        ∏ j, MvPolynomial.eval x (ell j) :=
      Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.eval x (ell j)) (Finset.mem_univ (g i))
    calc ∑ k, M s k * ψ y k
        = ∑ k, ∑ i, G s i * Fm i k * (∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j)) *
            ψ y k := by
          simp only [M,galeClearedMatrix_eval,Finset.sum_mul]
      _ = ∑ i, ∑ k, G s i * Fm i k * (∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j)) *
            ψ y k := Finset.sum_comm
      _ = ∑ i, G s i * (∏ j ∈ Finset.univ.erase (g i), MvPolynomial.eval x (ell j)) *
            (∑ k, Fm i k * ψ y k) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ i, (∏ j, MvPolynomial.eval x (ell j)) * (G s i * B.mulVec y.1 i) := by
          apply Finset.sum_congr rfl; intro i _
          rw [hFv,← hProd]; ring
      _ = (∏ j, MvPolynomial.eval x (ell j)) * (G.mulVec (B.mulVec y.1)) s := by
          rw [← Finset.mul_sum]; rfl
      _ = 0 := by rw [hG']; simp
  have hDim : finrank F S ≤ finrank F (LinearMap.ker M.mulVecLin) := by
    have hle : LinearMap.range ψ ≤ LinearMap.ker M.mulVecLin := by
      rintro _ ⟨y,rfl⟩; exact hImg y
    have := Submodule.finrank_mono hle
    rwa [LinearMap.finrank_range_of_inj hψ] at this
  exact minors_vanish_of_kernel_codim_le_one M (le_trans hKer (Nat.add_le_add_right hDim 1)) t t' k k'

/-- The cleared matrix has rank at most one as a polynomial matrix. -/
theorem galeClearedMatrix_minors [Infinite F] (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (hEll : ∀ j, ell j ≠ 0)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hExact : LinearMap.range B.mulVecLin = LinearMap.ker G.mulVecLin)
    (hFm : LinearMap.range Fm.mulVecLin = LinearMap.ker C.mulVecLin)
    (hFmInj : Function.Injective Fm.mulVecLin) (hB : Function.Injective B.mulVecLin)
    (hKer : ∀ x : Fin 3 → F, (∀ j, MvPolynomial.eval x (ell j) ≠ 0) →
      Fintype.card η ≤ finrank F (LinearMap.ker (C.mulVecLin ∘ₗ
        (termDiagonal (fun i => MvPolynomial.eval x (ell (g i)))) ∘ₗ B.mulVecLin)) + 1)
    (t t' : τ) (k k' : η) :
    galeClearedMatrix g ell G Fm t k * galeClearedMatrix g ell G Fm t' k' =
      galeClearedMatrix g ell G Fm t k' * galeClearedMatrix g ell G Fm t' k := by
  let P := ∏ j, ell j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hEll j)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hP
  apply MvPolynomial.funext
  intro x
  simp only [map_mul,map_sub,map_zero]
  by_cases hx : ∀ j, MvPolynomial.eval x (ell j) ≠ 0
  · rw [galeClearedMatrix_eval_minors g ell B C G Fm hExact hFm hFmInj hB x hx (hKer x hx),sub_self,
      mul_zero]
  · push_neg at hx
    obtain ⟨j,hj⟩ := hx
    have : MvPolynomial.eval x P = 0 := by
      simp only [P,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [this,zero_mul]

/-- Each cleared entry is homogeneous of degree `|κ| - 1` when the group forms are linear. -/
theorem galeClearedMatrix_isHomogeneous (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (hLin : ∀ j, (ell j).IsHomogeneous 1) (G : Matrix τ ι F) (Fm : Matrix ι η F) (t : τ) (k : η) :
    (galeClearedMatrix g ell G Fm t k).IsHomogeneous (Fintype.card κ - 1) := by
  apply IsHomogeneous.sum
  intro i _
  have h := IsHomogeneous.prod (Finset.univ.erase (g i)) ell (fun _ => 1) (fun j _ => hLin j)
  have hc : (Finset.univ.erase (g i)).card = Fintype.card κ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp only [Finset.sum_const,smul_eq_mul,mul_one,hc] at h
  simpa using (isHomogeneous_C (Fin 3) (G t i * Fm i k)).mul h

end OctonionRank
