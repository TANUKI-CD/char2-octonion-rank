import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OctonionRank

open Polynomial Module
open scoped BigOperators

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem polynomial_det_order_ge_column_orders
    (A : Matrix ι ι F[X]) (hA : A.det ≠ 0) (m : ι → ℕ)
    (h : ∀ i j, X ^ m j ∣ A i j) :
    (∑ j, m j) ≤ A.det.natTrailingDegree := by
  have hDiv : (X : F[X]) ^ (∑ j, m j) ∣ A.det := by
    rw [Matrix.det_apply']
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => h (σ j) j)
  rw [← rootMultiplicity_eq_natTrailingDegree',le_rootMultiplicity_iff hA,map_zero,sub_zero]
  exact hDiv

theorem polynomial_det_order_ge_after_column_change
    (A C : Matrix ι ι F[X]) (hA : A.det ≠ 0) (hC : C.det.coeff 0 ≠ 0)
    (m : ι → ℕ) (h : ∀ i j, X ^ m j ∣ (A*C) i j) :
    (∑ j, m j) ≤ A.det.natTrailingDegree := by
  have hC0 : C.det ≠ 0 := by
    intro he
    exact hC (by rw [he,coeff_zero])
  have hAC : (A*C).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hC0
  have he := polynomial_det_order_ge_column_orders (A*C) hAC m h
  have hCZ : C.det.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hC)
  rwa [Matrix.det_mul,natTrailingDegree_mul hA hC0,hCZ,add_zero] at he

theorem polynomial_det_order_ge_of_complementary_columns
    (K M : Matrix ι ι F[X]) (f : F[X]) (hKM : K*M = Matrix.scalar ι (X^2 * f))
    (hKdet : K.det ≠ 0) (B : Matrix ι ι F) (hB : B.det ≠ 0)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (hI : ∀ j ∈ I, ∃ y : ι → F, (M.map (Polynomial.eval 0)).mulVec y = B.col j)
    (hJ : ∀ j ∈ J, (K.map (Polynomial.eval 0)).mulVec (B.col j) = 0) :
    J.card + I.card ≤ K.det.natTrailingDegree := by
  classical
  let y (j : ι) (hj : j ∈ I) : ι → F := (hI j hj).choose
  let v (j : ι) : ι → F[X] := if hj : j ∈ I then M.mulVec (fun i => Polynomial.C (y j hj i))
    else fun i => Polynomial.C (B i j)
  let B' : Matrix ι ι F[X] := fun i j => v j i
  have hEval : B'.map (Polynomial.eval 0) = B := by
    ext i j
    change (v j i).eval 0 = B i j
    by_cases hj : j ∈ I
    · rw [show v j = _ from dite_eq_left hj]
      have hE := RingHom.map_mulVec (Polynomial.evalRingHom 0) M (fun i => Polynomial.C (y j hj i))
      have he := hE i
      change (M.mulVec (fun i => Polynomial.C (y j hj i)) i).eval 0 =
        (M.map (Polynomial.eval 0)).mulVec (fun i => (Polynomial.C (y j hj i)).eval 0) i at he
      rw [he]
      simp only [Polynomial.eval_C]
      exact congrFun (hI j hj).choose_spec i
    · change ((if h : j ∈ I then _ else fun i => Polynomial.C (B i j)) i).eval 0 = B i j
      rw [dite_eq_right hj,Polynomial.eval_C]
  have hB' : B'.det.coeff 0 ≠ 0 := by
    have he := (Polynomial.evalRingHom (0 : F)).map_det B'
    change B'.det.eval 0 = (B'.map (Polynomial.eval 0)).det at he
    rw [hEval,← Polynomial.coeff_zero_eq_eval_zero] at he
    rw [he]
    exact hB
  let n (j : ι) : ℕ := (if j ∈ J then 1 else 0) + (if j ∈ I then 1 else 0)
  have hN : (∑ j, n j) = J.card + I.card := by simp [n,Finset.sum_add_distrib]
  rw [← hN]
  apply polynomial_det_order_ge_after_column_change K B' hKdet hB' n
  intro i j
  change X ^ n j ∣ K.mulVec (v j) i
  by_cases hjI : j ∈ I
  · have hm : j ∈ J := hIJ hjI
    rw [show n j = 2 from by simp [n,hjI,hm],show v j = _ from dite_eq_left hjI, Matrix.mulVec_mulVec,hKM]
    have he : Matrix.scalar ι (X ^ 2 * f) = (X ^ 2 * f) • (1 : Matrix ι ι F[X]) := by
      ext a b
      by_cases h : a = b <;> simp [Matrix.scalar_apply,h]
    rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]
    exact ⟨f * Polynomial.C (y j hjI i),by simp [mul_assoc]⟩
  by_cases hjJ : j ∈ J
  · rw [show n j = 1 from by simp [n,hjI,hjJ],show v j = _ from dite_eq_right hjI]
    rw [X_pow_dvd_iff]
    intro d hd
    have hd0 : d = 0 := by omega
    subst d
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hE := RingHom.map_mulVec (Polynomial.evalRingHom 0) K (fun i => Polynomial.C (B i j))
    have he := hE i
    change (K.mulVec (fun i => Polynomial.C (B i j)) i).eval 0 =
      (K.map (Polynomial.eval 0)).mulVec (fun i => (Polynomial.C (B i j)).eval 0) i at he
    rw [he]
    simp only [Polynomial.eval_C]
    exact congrFun (hJ j hjJ) i
  · rw [show n j = 0 from by simp [n,hjI,hjJ],pow_zero]
    exact one_dvd _

omit [DecidableEq ι] in
theorem exists_basis_with_two_subspace_flags
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (U W : Submodule F V) (hUW : U ≤ W) (hDim : Module.finrank F V = Fintype.card ι) :
    ∃ b : Basis ι F V, ∃ I J : Finset ι, I ⊆ J ∧
      I.card = Module.finrank F U ∧ J.card = Module.finrank F W ∧
      (∀ j ∈ I, b j ∈ U) ∧ ∀ j ∈ J, b j ∈ W := by
  classical
  let U' := U.comap W.subtype
  obtain ⟨A,hA⟩ := Submodule.exists_isCompl U'
  obtain ⟨B,hB⟩ := Submodule.exists_isCompl W
  let e₁ := Submodule.prodEquivOfIsCompl U' A hA
  let e₂ := Submodule.prodEquivOfIsCompl W B hB
  let e := (e₁.prodCongr (LinearEquiv.refl F B)).trans e₂
  let u := Module.finBasis F U'
  let a := Module.finBasis F A
  let v := Module.finBasis F B
  let b := ((u.prod a).prod v).map e
  have hCard : Fintype.card ((Fin (Module.finrank F U') ⊕ Fin (Module.finrank F A)) ⊕
      Fin (Module.finrank F B)) = Fintype.card ι := (Module.finrank_eq_card_basis b).symm.trans hDim
  let t := Fintype.equivOfCardEq hCard
  let I := (Finset.univ : Finset (Fin (Module.finrank F U'))).map
    (Function.Embedding.inl.trans (Function.Embedding.inl.trans t.toEmbedding))
  let J := Finset.map (Function.Embedding.inl.trans t.toEmbedding)
    (Finset.univ : Finset (Fin (Module.finrank F U') ⊕ Fin (Module.finrank F A)))
  refine ⟨b.reindex t,I,J,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
  · change (Finset.univ.map _).card = _
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
    exact (Submodule.comapSubtypeEquivOfLe hUW).finrank_eq
  · change (Finset.univ.map _).card = _
    rw [Finset.card_map,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    rw [← Module.finrank_prod]
    exact e₁.finrank_eq
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    change b.reindex t (t (Sum.inl (Sum.inl i))) ∈ U
    have hu : ((u i : W) : V) ∈ U := (u i).2
    simpa [Basis.reindex_apply,b,e,e₁,e₂] using hu
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    change b.reindex t (t (Sum.inl i)) ∈ W
    simpa [Basis.reindex_apply,b,e,e₁,e₂] using (e₁ (u.prod a i)).2

theorem polynomial_det_order_lower_from_product_zero
    (K M : Matrix ι ι F[X]) (f : F[X]) (hKM : K*M = Matrix.scalar ι (X^2 * f)) (hKdet : K.det ≠ 0) :
    Module.finrank F ((K.map (Polynomial.eval 0)).mulVecLin.ker) +
      Module.finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) ≤ K.det.natTrailingDegree := by
  classical
  let K₀ := K.map (Polynomial.eval 0)
  let M₀ := M.map (Polynomial.eval 0)
  have h0 : K₀*M₀ = 0 := by
    have h := congrArg (fun A : Matrix ι ι F[X] => (Polynomial.evalRingHom (0 : F)).mapMatrix A) hKM
    rw [map_mul] at h
    change K₀*M₀ = _ at h
    rw [h]
    ext i j
    by_cases he : i = j <;> simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.scalar_apply,he]
  let U := M₀.mulVecLin.range
  let W := K₀.mulVecLin.ker
  have hUW : U ≤ W := by
    rintro _ ⟨v,rfl⟩
    change K₀.mulVec (M₀.mulVec v) = 0
    rw [Matrix.mulVec_mulVec,h0,Matrix.zero_mulVec]
  obtain ⟨b,I,J,hIJ,hI,hJ,hi,hj⟩ :=
    exists_basis_with_two_subspace_flags (ι := ι) U W hUW (Module.finrank_fintype_fun_eq_card F)
  let B : Matrix ι ι F := fun i j => b j i
  have hCols (j : ι) : B.col j = b j := rfl
  have hBmul : B.mulVec = b.equivFun.symm := by
    funext x i
    rw [Basis.equivFun_symm_apply]
    simp [B,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  have hB : B.det ≠ 0 := by
    have h : Function.Injective B.mulVec := hBmul.symm ▸ b.equivFun.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det (A := B)).mp (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero
  have h := polynomial_det_order_ge_of_complementary_columns K M f hKM hKdet B hB I J hIJ
    (fun j h => (hCols j).symm ▸ hi j h) (fun j h => (hCols j).symm ▸ hj j h)
  rwa [hJ,hI] at h

theorem polynomial_det_orders_of_complementary_product
    (K M : Matrix ι ι F[X]) (f : F[X]) (hF : f.coeff 0 ≠ 0)
    (hKM : K*M = Matrix.scalar ι (X^2 * f)) (hMK : M*K = Matrix.scalar ι (X^2 * f)) :
    K.det.natTrailingDegree =
      Module.finrank F ((K.map (Polynomial.eval 0)).mulVecLin.ker) +
        Module.finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) := by
  let n := Fintype.card ι
  have hf : f ≠ 0 := fun he => hF (by rw [he,coeff_zero])
  have hDet : K.det * M.det = (X^2 * f)^n := by
    have h := congrArg Matrix.det hKM
    rw [Matrix.det_mul] at h
    rw [h]
    have hScalar : Matrix.scalar ι (X^2 * f) = Matrix.diagonal (fun _ : ι => X^2 * f) := by
      ext i j
      simp [Matrix.scalar_apply]
    rw [hScalar,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]
  have hX : (X : F[X]) ≠ 0 := X_ne_zero
  have hRhs : ((X^2 : F[X]) * f)^n ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hX) hf)
  have hKdet : K.det ≠ 0 := fun he => hRhs (by rw [← hDet,he,zero_mul])
  have hMdet : M.det ≠ 0 := fun he => hRhs (by rw [← hDet,he,mul_zero])
  have hConst : (f^n).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hF
  have hOrder : K.det.natTrailingDegree + M.det.natTrailingDegree = 2*n := by
    rw [← natTrailingDegree_mul hKdet hMdet,hDet,mul_pow,← pow_mul,
      natTrailingDegree_mul (pow_ne_zero _ hX) (pow_ne_zero _ hf),natTrailingDegree_X_pow,
      natTrailingDegree_eq_zero.mpr (Or.inr hConst),add_zero]
  have hK := polynomial_det_order_lower_from_product_zero K M f hKM hKdet
  have hM := polynomial_det_order_lower_from_product_zero M K f hMK hMdet
  have hKdim := ((K.map (Polynomial.eval 0)).mulVecLin).finrank_range_add_finrank_ker
  have hMdim := ((M.map (Polynomial.eval 0)).mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hKdim hMdim
  change _ = n at hKdim
  change _ = n at hMdim
  omega

end OctonionRank
