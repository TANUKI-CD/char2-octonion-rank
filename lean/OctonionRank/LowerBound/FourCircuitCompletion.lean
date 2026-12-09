import OctonionRank.LowerBound.CompletedGalePencil
import OctonionRank.LowerBound.TermFrameMatrices

/-! Completions of the term frames and the cleared Schur orders for an arbitrary number
`8 + h` of local labels. These generalize the twelve-label versions in
`GaleCompletionFrames`, `TermFrameMatrices`, `ClearedRadicalSchur`, and `CompletedGalePencil`. -/

namespace OctonionRank

open Module Polynomial Matrix
open scoped BigOperators

section Frames

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- An injective input map and a surjective output map on a space of dimension `8 + h`
extend to two frames of `Vec 8 F × Vec h F`. -/
theorem four_circuit_term_completion_frames (h : ℕ)
    (B : Vec 8 F →ₗ[F] V) (C : V →ₗ[F] Vec 8 F)
    (hB : Function.Injective B) (hC : Function.Surjective C) (hV : finrank F V = 8 + h) :
    ∃ e f : (Vec 8 F × Vec h F) ≃ₗ[F] V,
      (∀ u, e (u,0) = B u) ∧ (∀ u v, C (f (u,v)) = u) := by
  have h8 : finrank F (Vec 8 F) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨K,hK⟩ := Submodule.exists_isCompl B.range
  have hBK := (Submodule.prodEquivOfIsCompl B.range K hK).finrank_eq
  rw [Module.finrank_prod,LinearMap.finrank_range_of_inj hB,h8,hV] at hBK
  have hK4 : finrank F K = h := by omega
  let eK := (Module.finBasisOfFinrankEq F K hK4).equivFun.symm
  let eB := LinearEquiv.ofInjective B hB
  let e := (eB.prodCongr eK).trans (Submodule.prodEquivOfIsCompl B.range K hK)
  obtain ⟨J,hJ⟩ := Submodule.exists_isCompl C.ker
  have hDim := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top,h8,hV] at hDim
  have hC4 : finrank F C.ker = h := by omega
  let e₀ := (Module.finBasisOfFinrankEq F C.ker hC4).equivFun.symm
  let C₁ := C.domRestrict J
  have hC₁ : Function.Bijective C₁ := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      refine le_antisymm ?_ bot_le
      intro u hu
      have h : (u : V) ∈ C.ker ⊓ J := ⟨hu,u.2⟩
      rw [hJ.disjoint.eq_bot,Submodule.mem_bot] at h
      exact (Submodule.mem_bot F).mpr (Subtype.ext h)
    · intro u
      obtain ⟨v,hv⟩ := hC u
      have hh : v ∈ C.ker ⊔ J := hJ.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
      refine ⟨⟨y,hy⟩,?_⟩
      change C y = u
      rw [← he,map_add,show C x = 0 from hx,zero_add] at hv
      exact hv
  let e₁ := (LinearEquiv.ofBijective C₁ hC₁).symm
  let f := (e₁.prodCongr e₀).trans (Submodule.prodEquivOfIsCompl J C.ker hJ.symm)
  refine ⟨e,f,fun u => ?_,fun u v => ?_⟩
  · change (eB u : V) + (eK 0 : V) = B u
    rw [map_zero]
    exact add_zero (B u)
  · change C ((e₁ u : V) + (e₀ v : V)) = u
    rw [map_add,show C (e₀ v) = 0 from (e₀ v).2,add_zero]
    exact (LinearEquiv.ofBijective C₁ hC₁).apply_symm_apply u

end Frames

section Matrices

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private theorem four_circuit_matrix_of_frame_mul_inverse
    {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (v : (κ → F) ≃ₗ[F] (ν → F)) :
    LinearMap.toMatrix' v.toLinearMap * LinearMap.toMatrix' v.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have hv : v.toLinearMap.comp v.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact v.apply_symm_apply
  rw [hv,LinearMap.toMatrix'_id]

/-- Matrix form of the completed frames for `8 + h` labels. -/
theorem four_circuit_term_completion_matrices (h : ℕ)
    (B : Matrix ι (Fin 8) F) (C : Matrix (Fin 8) ι F)
    (hB : Function.Injective B.mulVecLin) (hC : Function.Surjective C.mulVecLin)
    (hT : Fintype.card ι = 8 + h) :
    ∃ (E : Matrix (Fin 8 ⊕ Fin h) ι F) (E' : Matrix ι (Fin 8 ⊕ Fin h) F)
      (A : Matrix ι (Fin 8 ⊕ Fin h) F) (A' : Matrix (Fin 8 ⊕ Fin h) ι F),
      E*E' = 1 ∧ E'*E = 1 ∧ A*A' = 1 ∧ A'*A = 1 ∧
        (∀ i j, E (Sum.inl i) j = C i j) ∧ (∀ i j, A i (Sum.inl j) = B i j) := by
  have hT' : Module.finrank F (ι → F) = 8 + h := (Module.finrank_fintype_fun_eq_card F).trans hT
  obtain ⟨e,f,he,hf⟩ := four_circuit_term_completion_frames h B.mulVecLin C.mulVecLin hB hC hT'
  let s := LinearEquiv.sumArrowLequivProdArrow (Fin 8) (Fin h) F F
  let a := s.trans e
  let o := s.trans f
  let E := LinearMap.toMatrix' o.symm.toLinearMap
  let E' := LinearMap.toMatrix' o.toLinearMap
  let A := LinearMap.toMatrix' a.toLinearMap
  let A' := LinearMap.toMatrix' a.symm.toLinearMap
  refine ⟨E,E',A,A',four_circuit_matrix_of_frame_mul_inverse o.symm,
    four_circuit_matrix_of_frame_mul_inverse o,
    four_circuit_matrix_of_frame_mul_inverse a,four_circuit_matrix_of_frame_mul_inverse a.symm,?_,?_⟩
  · intro i j
    let w : ι → F := Pi.single j 1
    let u := s (o.symm w)
    have hU : f u = w := o.apply_symm_apply w
    have hOut := hf u.1 u.2
    change C.mulVecLin (f u) = u.1 at hOut
    rw [hU] at hOut
    change o.symm w (Sum.inl i) = C i j
    calc
      o.symm w (Sum.inl i) = u.1 i := rfl
      _ = C.mulVecLin w i := congrFun hOut.symm i
      _ = C i j := congrFun (Matrix.mulVec_single_one C j) i
  · intro i j
    have hIn : s (Pi.single (Sum.inl j) 1) = ((Pi.single j 1 : Vec 8 F), (0 : Vec h F)) := by
      apply Prod.ext
      · funext k
        simp [s, Pi.single_apply]
      · funext k
        simp [s]
    change e (s (Pi.single (Sum.inl j) 1)) i = B i j
    rw [hIn,he]
    exact congrFun (Matrix.mulVec_single_one B j) i

end Matrices

section Orders

variable {F : Type*} [Field F]

/-- The cleared Schur relation for a complementary block of arbitrary size: with `k` the
order of the completed determinant, `u + 8 = ell + k + card n`. -/
theorem four_circuit_cleared_radical_schur_orders
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (L H E : Matrix m m F[X]) (P U : Matrix m n F[X]) (Q V : Matrix n m F[X])
    (J G : Matrix n n F[X]) (a : F) (ha : a ≠ 0) (d : F[X]) (hd : d.coeff 0 ≠ 0)
    (hLH : L*H = (X^2*C a) • 1) (hHL : H*L = (X^2*C a) • 1)
    (hForward : fromBlocks L P Q J * fromBlocks E U V ((X : F[X]) • G) =
      (X*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) F[X]))
    (hBackward : fromBlocks E U V ((X : F[X]) • G) * fromBlocks L P Q J =
      (X*d) • (1 : Matrix (m ⊕ n) (m ⊕ n) F[X]))
    (hL0 : L.det ≠ 0) (hLOrder : L.det.natTrailingDegree = 8)
    (hComplete : (fromBlocks L P Q J).det ≠ 0) :
    let M := (X^2*C a) • J - Q*H*P
    let k := (fromBlocks L P Q J).det.natTrailingDegree
    let ell := finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range)
    let u := finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range)
    u + 8 = ell + k + Fintype.card n := by
  dsimp only
  let r : F[X] := X^2*C a
  let M := r • J - Q*H*P
  let k := (fromBlocks L P Q J).det.natTrailingDegree
  let h := Fintype.card n
  have hr : r ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr ha)
  have hrh : (r^h).natTrailingDegree = 2*h := by
    have he : r^h = X^(2*h) * C (a^h) := by
      simp only [r,mul_pow,← pow_mul,← map_pow]
    rw [he,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr (pow_ne_zero _ ha)),
      natTrailingDegree_X_pow,natTrailingDegree_C,add_zero]
  have hLHr : L*H = r • (1 : Matrix m m F[X]) := hLH
  have hDet : (fromBlocks L P Q J).det * r ^ h = L.det * M.det :=
    scaled_schur_determinant L H P Q J r hLHr
  have hM0 : M.det ≠ 0 := by
    intro he
    rw [he,mul_zero] at hDet
    exact mul_ne_zero hComplete (pow_ne_zero _ hr) hDet
  have hMOrder : k + 2*h = 8 + M.det.natTrailingDegree := by
    have hh := congrArg Polynomial.natTrailingDegree hDet
    rw [natTrailingDegree_mul hComplete (pow_ne_zero _ hr),natTrailingDegree_mul hL0 hM0,hrh,
      hLOrder] at hh
    exact hh
  have hScalar : (r*d) • (1 : Matrix n n F[X]) = Matrix.scalar n (X^2*(C a*d)) := by
    rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]
    exact congrArg (fun c : F[X] => Matrix.diagonal (fun _ : n => c)) (mul_assoc _ _ _)
  have hMG := scaled_schur_mul_inverse_corner L H E P U Q V J G r X d X_ne_zero hHL hForward
  have hGM := inverse_corner_mul_scaled_schur L H E P U Q V J G r X d X_ne_zero hLH hBackward
  change M*G = _ at hMG
  change G*M = _ at hGM
  rw [hScalar] at hMG hGM
  have hd' : (C a*d).coeff 0 ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero ha hd
  have hOrders := polynomial_det_orders_of_complementary_product M G _ hd' hMG hGM
  let ell := finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range)
  let u := finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range)
  let y := finrank F ((M.map (Polynomial.eval 0)).mulVecLin.ker)
  have hMdim := ((M.map (Polynomial.eval 0)).mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hMdim
  change ell + y = h at hMdim
  change M.det.natTrailingDegree = y+u at hOrders
  change u + 8 = ell + k + h
  omega

end Orders

section Pencil

variable {F ι m n : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem four_circuit_polynomial_constant_inverse_product {κ ν : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : Matrix κ ν F) (B : Matrix ν κ F) (h : A*B = 1) : A.map C * B.map C = 1 := by
  rw [← Matrix.map_mul,h,Matrix.map_one C (map_zero C) (map_one C)]

set_option maxHeartbeats 700000 in
/-- The completed radical pencil with a complementary block of arbitrary size. -/
theorem four_circuit_completed_gale_pencil_radical
    (r : F) (hr : r ≠ 0) (e : m ⊕ n ≃ ι)
    (O : Matrix (m ⊕ n) ι F) (O' : Matrix ι (m ⊕ n) F)
    (I : Matrix ι (m ⊕ n) F) (I' : Matrix (m ⊕ n) ι F)
    (hO : O*O' = 1) (hO' : O'*O = 1) (hI : I*I' = 1) (hI' : I'*I = 1)
    (S : Finset ι) (a b : ι → F) (hA : ∀ i ∈ S, a i ≠ 0)
    (hZ : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0)
    (hExceptional : ∑ i ∈ Finset.univ \ S, (b i)⁻¹ •
      Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)) = 0)
    (H : Matrix m m F[X])
    (hSlice : let L := (O.map C * diagonal (polynomialLinearWeights a b) * I.map C).toBlocks₁₁
      L*H = (X^2*C r) • 1 ∧ H*L = (X^2*C r) • 1 ∧ L.det ≠ 0 ∧ L.det.natTrailingDegree = 8) :
    let d := polynomialRegularDenominator S a b
    let P := O.map C * diagonal (polynomialLinearWeights a b) * I.map C
    let M := (X^2*C r) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
    let G := polynomialComparisonNumerator S a b
      (fun i => Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)))
    let k := (Finset.univ \ S).card
    M*G = (X^2*(C r*d)) • 1 ∧ G*M = (X^2*(C r*d)) • 1 ∧
      Module.finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range) + 8 =
        Module.finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) + k + Fintype.card n := by
  dsimp only at hSlice ⊢
  let d := polynomialRegularDenominator S a b
  let D := diagonal (polynomialLinearWeights a b)
  let J := diagonal (polynomialExceptionalInverseNumerator S a b)
  let P := O.map C * D * I.map C
  let Q := I'.map C * J * O'.map C
  let G := polynomialComparisonNumerator S a b
    (fun i => Matrix.of (fun j k : n => I' (Sum.inr j) i * O' i (Sum.inr k)))
  let M := (X^2*C r) • P.toBlocks₂₂ - P.toBlocks₂₁ * H * P.toBlocks₁₂
  let k := (Finset.univ \ S).card
  change M*G = (X^2*(C r*d)) • 1 ∧ G*M = (X^2*(C r*d)) • 1 ∧
      Module.finrank F ((G.map (Polynomial.eval 0)).mulVecLin.range) + 8 =
        Module.finrank F ((M.map (Polynomial.eval 0)).mulVecLin.range) + k + Fintype.card n
  have hd : d.coeff 0 ≠ 0 := by
    rw [polynomial_regular_denominator_constant]
    exact Finset.prod_ne_zero_iff.mpr hA
  obtain ⟨hDJ,hJD⟩ := polynomial_diagonal_numerator_product S a b hZ
  obtain ⟨hPQ,hQP⟩ := completed_term_inverse_product (O.map C) (O'.map C) (I.map C) (I'.map C)
    (four_circuit_polynomial_constant_inverse_product O O' hO)
    (four_circuit_polynomial_constant_inverse_product O' O hO')
    (four_circuit_polynomial_constant_inverse_product I I' hI)
    (four_circuit_polynomial_constant_inverse_product I' I hI')
    D J (X*d) hDJ hJD
  change P*Q = _ at hPQ
  change Q*P = _ at hQP
  have hCorner : Q.toBlocks₂₂ = (X : F[X]) • G := by
    let I₂ := I'.submatrix (Sum.inr : n → m ⊕ n) id
    let O₂ := O'.submatrix id (Sum.inr : n → m ⊕ n)
    have h := polynomial_corner_numerator_from_zero_exceptional_sum I₂ O₂ S a b hExceptional
    change (I'.map C * J * O'.map C).submatrix Sum.inr Sum.inr = _
    calc
      _ = (I'.map C * J).submatrix Sum.inr id * (O'.map C).submatrix id Sum.inr :=
        Matrix.submatrix_mul (I'.map C * J) (O'.map C) Sum.inr id Sum.inr Function.bijective_id
      _ = (I'.map C).submatrix Sum.inr id * J * (O'.map C).submatrix id Sum.inr := by
        have hSub := Matrix.submatrix_mul (I'.map C) J (Sum.inr : n → m ⊕ n)
          (id : ι → ι) (id : ι → ι) Function.bijective_id
        rw [Matrix.submatrix_id_id] at hSub
        exact congrArg (fun A : Matrix n ι F[X] => A * (O'.map C).submatrix id Sum.inr) hSub
      _ = _ := h
  have hQ : fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) = Q := by
    rw [← hCorner,Matrix.fromBlocks_toBlocks]
  have hPQ' : fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ *
      fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) = (X*d) • 1 := by
    rwa [Matrix.fromBlocks_toBlocks,hQ]
  have hQP' : fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ ((X : F[X]) • G) *
      fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ = (X*d) • 1 := by
    rwa [Matrix.fromBlocks_toBlocks,hQ]
  obtain ⟨hLH,hHL,hP0,hPOrd⟩ := hSlice
  obtain ⟨hD0,hDOrd⟩ := polynomial_diagonal_weights_determinant_order a b S hA hZ
  obtain ⟨hPDet,hPDetOrd⟩ := completed_term_polynomial_order e O O' I I' hO hI' D hD0
  change D.det.natTrailingDegree = k at hDOrd
  change P.det.natTrailingDegree = D.det.natTrailingDegree at hPDetOrd
  have hPC : (fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂).det ≠ 0 := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hPDet
  have hOrders := four_circuit_cleared_radical_schur_orders P.toBlocks₁₁ H Q.toBlocks₁₁
    P.toBlocks₁₂ Q.toBlocks₁₂ P.toBlocks₂₁ Q.toBlocks₂₁ P.toBlocks₂₂ G r hr d hd
    hLH hHL hPQ' hQP' hP0 hPOrd hPC
  dsimp only at hOrders
  rw [Matrix.fromBlocks_toBlocks,hPDetOrd,hDOrd] at hOrders
  have hR : (X^2*C r)*d = X^2*(C r*d) := mul_assoc _ _ _
  have hMG := scaled_schur_mul_inverse_corner _ _ _ _ _ _ _ _ _ _ _ _ X_ne_zero hHL hPQ'
  have hGM := inverse_corner_mul_scaled_schur _ _ _ _ _ _ _ _ _ _ _ _ X_ne_zero hLH hQP'
  rw [hR] at hMG hGM
  exact ⟨hMG,hGM,hOrders⟩

end Pencil

end OctonionRank
