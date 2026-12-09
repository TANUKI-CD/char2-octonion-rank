import OctonionRank.LowerBound.SingularSixCircuitPointOrders

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]
variable {ι κ τ η β γ : Type*} [Fintype ι] [Fintype κ]
  [Fintype τ] [Fintype η] [Fintype β] [Fintype γ]

/-- The cleared Gale matrix applied to a polynomial vector, regrouped by group lines. -/
theorem galeClearedMatrix_mulVec_regroup (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (G : Matrix τ ι F) (Fm : Matrix ι η F) (v : η → MvPolynomial (Fin 3) F) (t : τ) :
    ∑ k, galeClearedMatrix g ell G Fm t k * v k =
      ∑ j : κ, (∏ i ∈ Finset.univ.erase j, ell i) *
        ∑ i : labelGroup g j, G t i.1 • ∑ k, Fm i.1 k • v k := by
  simp only [galeClearedMatrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι)) (t := Finset.univ)
    (g := g) (fun i _ => Finset.mem_univ (g i))
    (fun i => ∑ k, MvPolynomial.C (G t i * Fm i k) * (∏ j ∈ Finset.univ.erase (g i), ell j) * v k)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,← Finset.sum_coe_sort (Finset.univ.filter fun i => g i = j)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : g i.1 = j := (Finset.mem_filter.mp i.2).2
  rw [hi,Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_eq_C_mul,map_mul]
  ring

/-- The Hilbert balance of one side of a rank-one Gale factorization. -/
theorem gale_side_quotient_bound (n d : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (hPrime : ∀ j, Prime (ell j).1) (hDistinct : ∀ i j, i ≠ j → ¬ (ell i).1 ∣ (ell j).1)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (J : Matrix ι η F)
    (hExact : LinearMap.range B.mulVecLin = LinearMap.ker G.mulVecLin)
    (hJ : Function.Injective J.mulVecLin) (hCJ : C * J = 0)
    (row : η → homogeneousSubmodule (Fin 3) F d) (h : MvPolynomial (Fin 3) F)
    (fvec : τ → MvPolynomial (Fin 3) F)
    (hK : ∀ t k, galeClearedMatrix g (fun j => (ell j).1) G J t k = h * fvec t * (row k).1) :
    let D := groupedHomogeneousMultiplication n g ell
    let L := (coefficientwiseMatrixMap C).comp (D.comp (coefficientwiseMatrixMap B))
    homogeneousRowQuotientDimension (n+1) d row + Fintype.card η * (n+3).choose 2 ≤
      (n+1+d+2).choose 2 + finrank F L.ker +
        ∑ j : κ, finrank F (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin.ker *
          (n+2) := by
  have hOut : ∀ v : η → homogeneousSubmodule (Fin 3) F (n+1),
      coefficientwiseMatrixMap C (coefficientwiseMatrixMap J v) = 0 := by
    intro v
    funext c
    rw [coefficientwise_matrix_map_apply]
    simp_rw [coefficientwise_matrix_map_apply,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_smul]
    have : ∑ i, C c i * J i k = 0 := by
      have := congrFun (congrFun hCJ c) k
      simpa [Matrix.mul_apply] using this
    rw [this,zero_smul]
  have hClear : ∀ v ∈ (homogeneousRowPairing (n+1) d row).ker, ∀ t : τ,
      (∑ j : κ, (∏ i ∈ Finset.univ.erase j, (ell i).1) *
        ((∑ i : labelGroup g j, G t i.1 • coefficientwiseMatrixMap J v i.1) :
          homogeneousSubmodule (Fin 3) F (n+1)).1) = 0 := by
    intro v hv t
    have hrow : ∑ k, (v k).1 * (row k).1 = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      rw [homogeneous_row_pairing_apply] at this
      simpa using this
    have hreg := galeClearedMatrix_mulVec_regroup g (fun j => (ell j).1) G J (fun k => (v k).1) t
    simp_rw [hK] at hreg
    have h0 : ∑ k, h * fvec t * (row k).1 * (v k).1 = 0 := by
      have : ∑ k, h * fvec t * (row k).1 * (v k).1 = h * fvec t * ∑ k, (v k).1 * (row k).1 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this,hrow,mul_zero]
    rw [h0] at hreg
    rw [hreg]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [Submodule.coe_sum,Submodule.coe_smul,coefficientwise_matrix_map_apply]
  have key := graded_gale_hilbert_dimension_balance n d g ell B C G J row hExact hJ hPrime hDistinct
    hOut (fun v hv t => by convert hClear v hv t)
  dsimp only at key ⊢
  exact key

theorem galeClearedMatrix_transpose (g : ι → κ) (ell : κ → MvPolynomial (Fin 3) F)
    (G : Matrix τ ι F) (Fm : Matrix ι η F) (t : τ) (k : η) :
    galeClearedMatrix g ell (Matrix.transpose Fm) (Matrix.transpose G) k t = galeClearedMatrix g ell G Fm t k := by
  simp only [galeClearedMatrix,Matrix.transpose_apply,mul_comm (Fm _ k)]

theorem two_mul_choose_two_add_two (m : ℕ) : 2 * (m+2).choose 2 = (m+1)*(m+2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 2 = (m+2) + 1 by ring,Nat.choose_succ_succ',Nat.choose_one_right,mul_add,ih]
    ring

theorem planeHilbertTwice_eq (m : ℕ) : planeHilbertTwice (m : ℤ) = 2 * ((m+2).choose 2 : ℕ) := by
  unfold planeHilbertTwice
  have h := congrArg (Nat.cast : ℕ → ℤ) (two_mul_choose_two_add_two m)
  push_cast at h
  linarith

/-- The `F`-defect of a group plus the restricted `F`-rank is the group size. -/
theorem galeGroup_lossF_add_rankF (g : ι → κ) (Fm : Matrix ι η F) (j : κ) :
    finrank F (LinearMap.ker (Matrix.submatrix (Matrix.transpose Fm) id (fun i : labelGroup g j => i.1)).mulVecLin) +
      galeGroupRankF g Fm j = (labelGroup g j).card := by
  have h := (Matrix.submatrix (Matrix.transpose Fm) id (fun i : labelGroup g j => i.1)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  have hT : Matrix.submatrix (Matrix.transpose Fm) id (fun i : labelGroup g j => i.1) =
      Matrix.transpose (Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id) := by
    ext a b; rfl
  have hr : finrank F (LinearMap.range (Matrix.submatrix (Matrix.transpose Fm) id (fun i : labelGroup g j => i.1)).mulVecLin) =
      galeGroupRankF g Fm j := by
    rw [galeGroupRankF,hT]
    exact Matrix.rank_transpose _
  omega

/-- One side of the Hilbert estimate in the form used by the slope argument. -/
theorem gale_side_slope_form (n d a b e : ℕ) (Q Lk : ℕ) (hn : 1 ≤ n)
    (hBal : Q + (e+1) * (n+3).choose 2 ≤ (n+1+d+2).choose 2 + Lk + a * (n+2))
    (hL : Lk + b * (n+1) + (b - 1) = e * (n+3).choose 2) (hb : 1 ≤ b) :
    2 * (Q : ℤ) ≤ 2 * ((d : ℤ) + a - b) * (n+1 : ℕ) + ((d : ℤ)*d + 3*d + 2*a - 2*b + 2) := by
  have hP := pole_hilbert_polynomial_difference ((n+1 : ℕ) : ℤ) d a b
  have h1 := planeHilbertTwice_eq (n+1+d)
  have h2 := planeHilbertTwice_eq (n+1)
  push_cast at h1 h2 hP
  rw [show ((n:ℤ) + 1 + d) = (n+1+d : ℕ) by push_cast; ring] at hP
  rw [show ((n:ℤ) + 1) = (n+1 : ℕ) by push_cast; ring] at hP
  rw [planeHilbertTwice_eq,planeHilbertTwice_eq] at hP
  rw [← hP]
  have hb' : ((b - 1 : ℕ) : ℤ) = b - 1 := by omega
  have hBal' : (Q : ℤ) + (e+1) * ((n+3).choose 2 : ℕ) ≤ ((n+1+d+2).choose 2 : ℕ) + Lk + a * (n+2) := by
    exact_mod_cast hBal
  have hL' : (Lk : ℤ) + b * (n+1) + (b - 1) = e * ((n+3).choose 2 : ℕ) := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hL
    push_cast at this
    rw [hb'] at this
    linarith
  have e1 : (n+1+2 : ℕ) = n + 3 := by ring
  rw [e1]
  push_cast
  nlinarith [hBal',hL']

/-- The `F`-defect of a group. -/
noncomputable def galeGroupLossF (g : ι → κ) (Fm : Matrix ι η F) (j : κ) : ℕ :=
  finrank F (LinearMap.ker (Matrix.submatrix (Matrix.transpose Fm) id
    (fun i : labelGroup g j => i.1)).mulVecLin)

theorem sum_labelGroup_card (g : ι → κ) : ∑ j : κ, (labelGroup g j).card = Fintype.card ι := by
  rw [← Finset.card_univ,Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (g i))]
  rfl

/-- Assembly of the graded estimates on both sides of a homogeneous rank-one Gale factorization:
the degree formulae, the quotient bounds, the pole characterization, and the common factor. -/
theorem gale_degree_assembly (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (hPrime : ∀ j, Prime (ell j).1) (hDistinct : ∀ i j, i ≠ j → ¬ (ell i).1 ∣ (ell j).1)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hExact : LinearMap.range B.mulVecLin = LinearMap.ker G.mulVecLin)
    (hExactT : LinearMap.range (Matrix.transpose C).mulVecLin =
      LinearMap.ker (Matrix.transpose Fm).mulVecLin)
    (hFm : Function.Injective Fm.mulVecLin) (hGT : Function.Injective (Matrix.transpose G).mulVecLin)
    (hCF : C * Fm = 0) (hGB : G * B = 0)
    (hIncl : ∀ j, LinearMap.ker (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin ≤
      LinearMap.range (Matrix.submatrix Fm (fun i : labelGroup g j => i.1) id).mulVecLin)
    (h : MvPolynomial (Fin 3) F) (f : τ → MvPolynomial (Fin 3) F) (q : η → MvPolynomial (Fin 3) F)
    (dh df dq : ℕ) (hh0 : h ≠ 0) (hh : h.IsHomogeneous dh) (hf : ∀ t, (f t).IsHomogeneous df)
    (hq : ∀ k, (q k).IsHomogeneous dq) (hfP : ∀ p, (∀ t, p ∣ f t) → IsUnit p)
    (hqP : ∀ p, (∀ k, p ∣ q k) → IsUnit p) (hDeg : dh + df + dq = Fintype.card κ - 1)
    (hEq : ∀ t k, galeClearedMatrix g (fun j => (ell j).1) G Fm t k = h * f t * q k)
    (bg bf eη eτ : ℕ) (hbg : 1 ≤ bg) (hbf : 1 ≤ bf) (hκ : 1 ≤ Fintype.card κ)
    (hCard : Fintype.card ι = bg + bf + 1) (hη : Fintype.card η = eη + 1)
    (hτ : Fintype.card τ = eτ + 1)
    (hLg : ∀ n, 1 ≤ n → finrank F ((coefficientwiseMatrixMap C).comp
      ((groupedHomogeneousMultiplication n g ell).comp (coefficientwiseMatrixMap B))).ker +
        bg * (n+1) + (bg - 1) = eη * (n+3).choose 2)
    (hLf : ∀ n, 1 ≤ n → finrank F ((coefficientwiseMatrixMap (Matrix.transpose B)).comp
      ((groupedHomogeneousMultiplication n g ell).comp
        (coefficientwiseMatrixMap (Matrix.transpose C)))).ker + bf * (n+1) + (bf - 1) =
          eτ * (n+3).choose 2) :
    dq + ∑ j, galeGroupLossG g G j = bg ∧ df + ∑ j, galeGroupLossF g Fm j = bf ∧
    (∀ n, 1 ≤ n → 2 * homogeneousRowQuotientDimension (n+1) dq (fun k => ⟨q k,hq k⟩) ≤
      dq * dq + dq + 2) ∧
    (∀ n, 1 ≤ n → 2 * homogeneousRowQuotientDimension (n+1) df (fun t => ⟨f t,hf t⟩) ≤
      df * df + df + 2) ∧
    (∀ j, galeGroupResidue g G Fm j ≠ 0 ↔
      galeGroupLossG g G j + galeGroupLossF g Fm j + 1 = (labelGroup g j).card) ∧
    (∀ j, galeGroupLossG g G j + galeGroupLossF g Fm j ≤ (labelGroup g j).card ∧
      (labelGroup g j).card ≤ galeGroupLossG g G j + galeGroupLossF g Fm j + 1) ∧
    ∃ c0 : F, c0 ≠ 0 ∧ h = MvPolynomial.C c0 *
      ∏ j ∈ Finset.univ.filter (fun j => galeGroupResidue g G Fm j = 0), (ell j).1 := by
  let aG := ∑ j, galeGroupLossG g G j
  let aF := ∑ j, galeGroupLossF g Fm j
  let qrow : η → homogeneousSubmodule (Fin 3) F dq := fun k => ⟨q k,hq k⟩
  let frow : τ → homogeneousSubmodule (Fin 3) F df := fun t => ⟨f t,hf t⟩
  -- the two Hilbert balances in slope form
  have Sg (n : ℕ) (hn : 1 ≤ n) := by
    have H := gale_side_quotient_bound n dq g ell hPrime hDistinct B C G Fm hExact hFm hCF qrow h f
      (fun t k => hEq t k)
    dsimp only at H
    rw [← Finset.sum_mul,hη] at H
    exact gale_side_slope_form n dq aG bg eη _ _ hn H (hLg n hn) hbg
  have hBG : Matrix.transpose B * Matrix.transpose G = 0 := by
    rw [← Matrix.transpose_mul,hGB,Matrix.transpose_zero]
  have Sf (n : ℕ) (hn : 1 ≤ n) := by
    have H := gale_side_quotient_bound n df g ell hPrime hDistinct (Matrix.transpose C)
      (Matrix.transpose B) (Matrix.transpose Fm) (Matrix.transpose G) hExactT hGT hBG frow h q
      (fun k t => by rw [galeClearedMatrix_transpose,hEq]; ring)
    dsimp only at H
    rw [← Finset.sum_mul,hτ] at H
    exact gale_side_slope_form n df aF bf eτ _ _ hn H (hLf n hn) hbf
  -- slopes
  let P₁ : ℕ → ℕ := fun m => homogeneousRowQuotientDimension (m - 1 + 1) dq qrow
  let P₂ : ℕ → ℕ := fun m => homogeneousRowQuotientDimension (m - 1 + 1) df frow
  have h₁ : ∀ m, 2 ≤ m → 2 * (P₁ m : ℤ) ≤ 2 * ((dq : ℤ) + aG - bg) * m +
      ((dq : ℤ)*dq + 3*dq + 2*aG - 2*bg + 2) := by
    intro m hm
    have := Sg (m-1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    simpa [P₁,show m - 1 + 1 = m by omega] using this
  have h₂ : ∀ m, 2 ≤ m → 2 * (P₂ m : ℤ) ≤ 2 * ((df : ℤ) + aF - bf) * m +
      ((df : ℤ)*df + 3*df + 2*aF - 2*bf + 2) := by
    intro m hm
    have := Sf (m-1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    simpa [P₂,show m - 1 + 1 = m by omega] using this
  have hLow₁ := pole_hilbert_slope_nonnegative dq aG bg 2 P₁ h₁
  have hLow₂ := pole_hilbert_slope_nonnegative df aF bf 2 P₂ h₂
  -- residue counting
  have hGroup (j : κ) : galeGroupLossG g G j + galeGroupLossF g Fm j ≤ (labelGroup g j).card ∧
      (galeGroupResidue g G Fm j ≠ 0 →
        galeGroupLossG g G j + galeGroupLossF g Fm j + 1 ≤ (labelGroup g j).card) := by
    obtain ⟨r1,r2⟩ := galeGroup_residue_rank g G Fm j (hIncl j)
    have r3 := galeGroup_lossF_add_rankF g Fm j
    refine ⟨by rw [galeGroupLossF]; omega,fun hne => ?_⟩
    by_contra hc
    exact hne (r2 (by rw [galeGroupLossF] at hc; omega))
  let Np := Finset.univ.filter (fun j => galeGroupResidue g G Fm j ≠ 0)
  let Nn := Finset.univ.filter (fun j => galeGroupResidue g G Fm j = 0)
  have hκsplit : Np.card + Nn.card = Fintype.card κ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
      (fun j => galeGroupResidue g G Fm j ≠ 0)
    simpa [Np,Nn] using this
  have hSumLe : (∑ j, (galeGroupLossG g G j + galeGroupLossF g Fm j +
      if galeGroupResidue g G Fm j ≠ 0 then 1 else 0)) ≤ ∑ j, (labelGroup g j).card := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hne
    · exact (hGroup j).2 hne
    · simpa using (hGroup j).1
  have hSumSplit : (∑ j, (galeGroupLossG g G j + galeGroupLossF g Fm j +
      if galeGroupResidue g G Fm j ≠ 0 then 1 else 0)) = aG + aF + Np.card := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
      Finset.sum_const,smul_eq_mul,mul_one,add_zero]
  rw [hSumSplit,sum_labelGroup_card] at hSumLe
  -- degree of the common factor
  have hDvd : (∏ j ∈ Nn, (ell j).1) ∣ h :=
    prod_group_forms_dvd (fun j => (ell j).1) hPrime hDistinct h Nn (fun j hj =>
      group_form_dvd_common_factor g (fun j => (ell j).1) hPrime G Fm h f q hfP hqP hEq j
        (Finset.mem_filter.mp hj).2)
  obtain ⟨r,hr⟩ := hDvd
  have hProdHom : (∏ j ∈ Nn, (ell j).1).IsHomogeneous Nn.card := by
    have := IsHomogeneous.prod Nn (fun j => (ell j).1) (fun _ => 1) (fun j _ => (ell j).2)
    simpa using this
  have hProd0 : (∏ j ∈ Nn, (ell j).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (hPrime j).ne_zero)
  have hr0 : r ≠ 0 := fun hz => hh0 (by rw [hr,hz,mul_zero])
  have hDegH : h.totalDegree = Nn.card + r.totalDegree := by
    rw [hr,totalDegree_mul_of_isDomain hProd0 hr0,hProdHom.totalDegree hProd0]
  have hdh : h.totalDegree = dh := hh.totalDegree hh0
  -- balance
  have hBal : dq + df + aG + aF = bg + bf := by omega
  obtain ⟨e₁,e₂,b₁,b₂⟩ := pole_hilbert_bounds_after_degree_balance dq df aG aF bg bf 2 P₁ P₂
    (by omega) h₁ h₂
  have hTight : aG + aF + Np.card = Fintype.card ι := by omega
  rw [← hSumSplit,← sum_labelGroup_card g] at hTight
  have hEach := (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) => by
    split_ifs with hne
    · exact (hGroup j).2 hne
    · simpa using (hGroup j).1)).mp hTight
  refine ⟨e₁,e₂,fun n hn => ?_,fun n hn => ?_,?_,fun j => ?_,?_⟩
  · have := b₁ (n+1) (by omega)
    simpa [P₁] using this
  · have := b₂ (n+1) (by omega)
    simpa [P₂] using this
  · -- each group is tight
    intro j
    have hj := hEach j (Finset.mem_univ j)
    constructor
    · intro hne; rw [if_pos hne] at hj; exact hj
    · intro hc hz
      rw [if_neg (not_not.mpr hz)] at hj
      omega
  · have hj := hEach j (Finset.mem_univ j)
    split_ifs at hj <;> omega
  · have hrdeg : r.totalDegree = 0 := by omega
    have hrC := totalDegree_eq_zero_iff_eq_C.mp hrdeg
    refine ⟨r.coeff 0,fun hz => hr0 (by rw [hrC,hz,map_zero]),?_⟩
    rw [hr,mul_comm]
    conv_lhs => rw [hrC]

end OctonionRank
