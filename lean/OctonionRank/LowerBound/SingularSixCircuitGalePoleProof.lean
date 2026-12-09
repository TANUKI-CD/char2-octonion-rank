import OctonionRank.LowerBound.SingularSixCircuitGaleTranslate

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

universe u

variable {F : Type u} [Field F]

section Setup

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → (Fin 3 → F) →ₗ[F] F}
  (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F) (FG : FormGrouping α)
  (hFactor : ∀ x : Fin 3 → F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
    C.comp ((termDiagonal (fun i => α i x)).comp B))

include hFactor in
/-- A second-mode rank-seven factorization kills the sixth coordinate vector. -/
theorem gale_B_kills_e6 (hb : finrank F (LinearMap.range B) = 7) :
    LinearMap.ker B = Submodule.span F {(Pi.single 6 1 : Vec 8 F)} := by
  have hk : finrank F (LinearMap.ker B) = 1 := by
    have := B.finrank_range_add_finrank_ker
    rw [hb,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this
    omega
  have hsub : LinearMap.ker B ≤ Submodule.span F {(Pi.single 6 1 : Vec 8 F)} := by
    intro v hv
    have hz : ∀ w ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), zorn w v = 0 := by
      rintro _ ⟨x,rfl⟩
      change zorn (canonicalSingularThree.mulVec x) v = 0
      have := congrArg (fun L => L v) (hFactor x)
      change zorn _ v = C (fun i => α i x * B v i) at this
      rw [this]
      have hv' : B v = 0 := hv
      simp [hv']
      exact C.map_zero
    have hcoord := zorn_canonical_right_annihilator v hz
    rw [Submodule.mem_span_singleton]
    refine ⟨v 6,?_⟩
    funext i
    by_cases hi : i = 6
    · subst hi; simp
    · simp [Pi.single_apply,hi,hcoord i hi]
  apply Submodule.eq_of_le_of_finrank_le hsub
  rw [hk,finrank_span_singleton]
  exact Pi.single_ne_zero_iff.mpr one_ne_zero

include hFactor in
theorem galeBm_range_eq (hb : finrank F (LinearMap.range B) = 7) :
    LinearMap.range (galeBm B FG).mulVecLin =
      (LinearMap.range B).map (termDiagonalEquiv FG.scale FG.scale_ne).toLinearMap := by
  have hk := gale_B_kills_e6 B C hFactor hb
  have he6 : B (Pi.single 6 1) = 0 := by
    have : (Pi.single 6 1 : Vec 8 F) ∈ LinearMap.ker B := by
      rw [hk]; exact Submodule.mem_span_singleton_self _
    exact this
  ext w
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨B (extSeven y),⟨_,rfl⟩,?_⟩
    funext i
    change FG.scale i * B (extSeven y) i = (galeBm B FG).mulVec y i
    rw [galeBm_mulVec]
  · rintro ⟨_,⟨Y,rfl⟩,rfl⟩
    refine ⟨fun k => Y (sevenCoord k),?_⟩
    funext i
    rw [Matrix.mulVecLin_apply,galeBm_mulVec]
    change _ = FG.scale i * B Y i
    have hdec : Y = extSeven (fun k => Y (sevenCoord k)) + Y 6 • (Pi.single 6 1 : Vec 8 F) := by
      funext o; fin_cases o <;> simp [extSeven,sevenCoord]
    conv_rhs => rw [hdec,map_add,map_smul,he6,smul_zero,add_zero]

include hFactor in
theorem galeBm_injective (hb : finrank F (LinearMap.range B) = 7) :
    Function.Injective (galeBm B FG).mulVecLin := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro y hy
  have hy' : (galeBm B FG).mulVec y = 0 := hy
  have hB : B (extSeven y) = 0 := by
    funext i
    have := congrFun hy' i
    rw [galeBm_mulVec] at this
    exact (mul_eq_zero.mp this).resolve_left (FG.scale_ne i)
  have hmem : extSeven y ∈ LinearMap.ker B := hB
  rw [gale_B_kills_e6 B C hFactor hb,Submodule.mem_span_singleton] at hmem
  obtain ⟨c,hc⟩ := hmem
  have h6 : c = 0 := by
    have := congrFun hc 6
    simpa [extSeven] using this
  rw [h6,zero_smul] at hc
  apply extSeven_injective
  exact hc.symm.trans (map_zero _).symm

theorem galeCm_range : LinearMap.range (galeCm C).mulVecLin = LinearMap.range C := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨v,(galeCm_mulVec C v).symm⟩
  · rintro ⟨v,rfl⟩; exact ⟨v,galeCm_mulVec C v⟩

theorem outputEvaluation_eq_transpose (z : Vec 8 F) :
    outputEvaluation C z = (Matrix.transpose (galeCm C)).mulVec z := by
  funext i
  simp [outputEvaluation,galeCm,Matrix.mulVec,dotProduct,dot,Matrix.transpose_apply]

end Setup

/-- The graded pole bound when the output factors span all eight dimensions, together with the
fact that each group loses one or no rank beyond its two defects. -/
theorem zorn_graded_pole_bound_eight_detailed [Infinite F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ι → Vec 3 F →ₗ[F] F) (hα : ∀ i, α i ≠ 0)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
      C.comp ((termDiagonal (fun i => α i x)).comp B))
    (hb : finrank F B.range = 7) (hc : finrank F C.range = 8)
    (hbc : finrank F B.range + finrank F C.range = Fintype.card ι + 3) :
    (∀ J ∈ formGroups α, galeLossB B J + galeLossC C J ≤ J.card ∧
      J.card ≤ galeLossB B J + galeLossC C J + 1) ∧
    (∑ J ∈ formGroups α, galeLossB B J) + 2 ≤ finrank F B.range ∧
    (∑ J ∈ formGroups α, galeLossC C J) + 2 ≤ finrank F C.range ∧
    ∀ X : Finset (Vec 3 F), (∀ x ∈ X, x ≠ 0) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ s : F, x ≠ s • y) →
      ∃ sB sC : Vec 3 F → ℕ,
        (∀ x ∈ X, poleCountAt α B C x ≤ sB x + sC x + 1) ∧
        (∑ x ∈ X, (sB x + 1).choose 2) * 2 ≤
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) *
            (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) +
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) + 2 ∧
        (∑ x ∈ X, (sC x + 1).choose 2) * 2 ≤
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) *
            (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) +
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) + 2 := by
  have FG : FormGrouping α := Classical.choice (exists_formGrouping α hα)
  have hcard : Fintype.card ι = 12 := by omega
  let Bm := galeBm B FG
  let Cm := galeCm C
  have hBmInj := galeBm_injective B C FG hFactor hb
  have hBmRange := galeBm_range_eq B C FG hFactor hb
  have hCmRange : finrank F (LinearMap.range Cm.mulVecLin) = 8 := by rw [galeCm_range,hc]
  have hBmRank : finrank F (LinearMap.range Bm.mulVecLin) = 7 := by
    rw [LinearMap.finrank_range_of_inj hBmInj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  -- Gale bases
  obtain ⟨p,Z,hZi,hZr,hp⟩ := exists_kernel_basis_matrix (Matrix.transpose Bm)
  obtain ⟨q',Fm,hFi,hFr,hq'⟩ := exists_kernel_basis_matrix Cm
  let G := Matrix.transpose Z
  have hExact : LinearMap.range Bm.mulVecLin = LinearMap.ker G.mulVecLin := by
    have := ker_transpose_kernel_basis (Matrix.transpose Bm) Z hZi hZr
    rw [Matrix.transpose_transpose] at this
    exact this.symm
  have hExactT : LinearMap.range (Matrix.transpose Cm).mulVecLin =
      LinearMap.ker (Matrix.transpose Fm).mulVecLin :=
    (ker_transpose_kernel_basis Cm Fm hFi hFr).symm
  have hGT : Function.Injective (Matrix.transpose G).mulVecLin := by
    rw [Matrix.transpose_transpose]; exact hZi
  have hp5 : p = 5 := by
    have h1 := (Matrix.transpose Bm).mulVecLin.finrank_range_add_finrank_ker
    have h2 : finrank F (LinearMap.range (Matrix.transpose Bm).mulVecLin) = 7 := by
      have := Matrix.rank_transpose Bm
      rw [Matrix.rank,Matrix.rank] at this
      rw [this,hBmRank]
    rw [Module.finrank_fintype_fun_eq_card,hcard,h2] at h1
    omega
  have hq4 : q' = 4 := by
    have h1 := Cm.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,hcard,hCmRange] at h1
    omega
  subst hp5 hq4
  have hCF : Cm * Fm = 0 := by
    ext i k
    have : Fm.mulVec (Pi.single k 1) ∈ LinearMap.ker Cm.mulVecLin := by rw [← hFr]; exact ⟨_,rfl⟩
    have h := congrFun (show Cm.mulVec (Fm.mulVec (Pi.single k 1)) = 0 from this) i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h
  have hGB : G * Bm = 0 := by
    ext t k
    have : Bm.mulVec (Pi.single k 1) ∈ LinearMap.ker G.mulVecLin := by rw [← hExact]; exact ⟨_,rfl⟩
    have h := congrFun (show G.mulVec (Bm.mulVec (Pi.single k 1)) = 0 from this) t
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h
  -- group forms
  let ell := galeEll FG
  have hEll (j : FG.κ) : (ell j).1 ≠ 0 := (formPolynomial_prime (FG.form_ne j)).ne_zero
  have hLin (j : FG.κ) : ((ell j).1).IsHomogeneous 1 := (ell j).2
  have hPrime (j : FG.κ) : Prime (ell j).1 := formPolynomial_prime (FG.form_ne j)
  have hDistinct (i j : FG.κ) (hij : i ≠ j) : ¬ (ell i).1 ∣ (ell j).1 := by
    obtain ⟨v,_,hv⟩ := generic_kernel_point_avoiding_other_linear_forms
      (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; decide) FG.form FG.form_ne FG.sep i
    exact formPolynomial_not_dvd v ((hv i).mpr rfl) (fun h => hij ((hv j).mp h).symm)
  have hEvalEll (j : FG.κ) (x : Fin 3 → F) : MvPolynomial.eval x (ell j).1 = FG.form j x :=
    formPolynomial_eval _ x
  -- rank one and factorization
  have hKer (x : Fin 3 → F) (hx : ∀ j, MvPolynomial.eval x (ell j).1 ≠ 0) :
      finrank F (LinearMap.ker (Cm.mulVecLin ∘ₗ
        (termDiagonal (fun i => MvPolynomial.eval x (ell (FG.g i)).1)) ∘ₗ Bm.mulVecLin)) = 3 := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      exact hx (FG.g i) (by rw [hEvalEll]; exact map_zero _)
    exact gale_slice_kernel_finrank B C FG hFactor x hx0
  have hMinors := galeClearedMatrix_minors FG.g (fun j => (ell j).1) hEll Bm Cm G Fm hExact hFr hFi
    hBmInj (fun x hx => by rw [hKer x hx]; simp)
  obtain ⟨x0,hx0⟩ := finite_nonzero_forms_avoid_zeros FG.form Finset.univ (fun j _ => FG.form_ne j)
  have hx0' (j : FG.κ) : MvPolynomial.eval x0 (ell j).1 ≠ 0 := by
    rw [hEvalEll]; exact hx0 j (Finset.mem_univ _)
  have hNZ := galeClearedMatrix_exists_ne_zero FG.g (fun j => (ell j).1) Bm Cm G Fm hExact hFr hFi
    x0 hx0' (by rw [hKer x0 hx0']; simp)
  obtain ⟨h,f,q,dh,df,dq,hh0,hhH,hfH,hqH,hfP,hqP,hDeg,hEq⟩ :=
    galeClearedMatrix_homogeneous_factorization FG.g (fun j => (ell j).1) hLin G Fm hMinors hNZ
  -- the degree assembly
  have hκ : 1 ≤ Fintype.card FG.κ := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact Fintype.card_pos_iff.mpr ⟨FG.g i⟩
  obtain ⟨e₁,e₂,hQq,hQf,hPole,hTightJ,c0,hc0,hhform⟩ := gale_degree_assembly FG.g ell hPrime hDistinct Bm Cm G Fm
    hExact hExactT hFi hGT hCF hGB (fun j => gale_residue_inclusion B C FG hFactor G Fm hExact hFr j)
    h f q dh df dq hh0 hhH hfH hqH hfP hqP hDeg hEq 5 6 3 4 (by norm_num) (by norm_num) hκ
    (by omega) (by simp) (by simp)
    (fun n hn => gale_second_graded_kernel_dimension B C FG hFactor n hn)
    (fun n hn => gale_output_graded_kernel_dimension B C FG hFactor n hn)
  -- translations of the defects
  have hLB (j : FG.κ) : galeLossB B (labelGroup FG.g j) = galeGroupLossG FG.g G j := by
    rw [galeLossB,← finrank_map_diagonal_inf_supported FG.scale FG.scale_ne,← hBmRange,hExact,
      finrank_ker_inf_supported]
    rfl
  have hOE : LinearMap.range (outputEvaluation C) = LinearMap.range (Matrix.transpose Cm).mulVecLin := by
    rw [show outputEvaluation C = (Matrix.transpose Cm).mulVecLin from
      LinearMap.ext (outputEvaluation_eq_transpose C)]
  have hLC (j : FG.κ) : galeLossC C (labelGroup FG.g j) = galeGroupLossF FG.g Fm j := by
    rw [galeLossC,hOE,hExactT,finrank_ker_inf_supported]
    rfl
  have hSumB : ∑ J ∈ formGroups α, galeLossB B J = ∑ j, galeGroupLossG FG.g G j := by
    rw [sum_formGroups FG]; exact Finset.sum_congr rfl (fun j _ => hLB j)
  have hSumC : ∑ J ∈ formGroups α, galeLossC C J = ∑ j, galeGroupLossF FG.g Fm j := by
    rw [sum_formGroups FG]; exact Finset.sum_congr rfl (fun j _ => hLC j)
  refine ⟨fun J hJ => ?_,by rw [hSumB,hb]; omega,by rw [hSumC,hc]; omega,fun X hX0 hNP => ?_⟩
  · rw [formGroups_eq_image FG] at hJ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hJ
    rw [hLB,hLC]
    exact hTightJ j
  obtain ⟨sq,sf,hcount,hjq,hjf⟩ := gale_pole_charge_bound FG.g ell hLin hEll G Fm h f q df dq hfH hqH hEq
    c0 hc0 hhform hQq hQf X hX0 hNP
  refine ⟨fun x => if hx : x ∈ X then sq ⟨x,hx⟩ else 0,fun x => if hx : x ∈ X then sf ⟨x,hx⟩ else 0,
    fun x hx => ?_,?_,?_⟩
  · have hpc : poleCountAt α B C x = (Finset.univ.filter (fun j => galeGroupResidue FG.g G Fm j ≠ 0 ∧
        MvPolynomial.eval x (ell j).1 = 0)).card := by
      rw [poleCountAt]
      trans (Finset.univ.filter (fun j : FG.κ => IsPoleGroup B C (labelGroup FG.g j) ∧
        ∀ i ∈ labelGroup FG.g j, α i x = 0)).card
      · convert card_filter_formGroups FG (fun J => IsPoleGroup B C J ∧ ∀ i ∈ J, α i x = 0)
      · congr 1
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rw [IsPoleGroup,hLB,hLC,← hPole j,group_vanish_iff FG j x,hEvalEll]
    simp only []
    rw [hpc,dif_pos hx,dif_pos hx]
    refine le_trans (le_of_eq ?_) ((hcount ⟨x,hx⟩).trans (le_of_eq (by ring)))
    congr 1
  · rw [hb,hSumB,show 7 - 2 - ∑ j, galeGroupLossG FG.g G j = dq by omega,mul_comm]
    rw [← Finset.sum_coe_sort X]
    simpa [dif_pos] using hjq
  · rw [hc,hSumC,show 8 - 2 - ∑ j, galeGroupLossF FG.g Fm j = df by omega,mul_comm]
    rw [← Finset.sum_coe_sort X]
    simpa [dif_pos] using hjf

/-- The graded pole bound when the output factors span all eight dimensions. -/
theorem zorn_graded_pole_bound_eight [Infinite F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ι → Vec 3 F →ₗ[F] F) (hα : ∀ i, α i ≠ 0)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
      C.comp ((termDiagonal (fun i => α i x)).comp B))
    (hb : finrank F B.range = 7) (hc : finrank F C.range = 8)
    (hbc : finrank F B.range + finrank F C.range = Fintype.card ι + 3) :
    (∑ J ∈ formGroups α, galeLossB B J) + 2 ≤ finrank F B.range ∧
    (∑ J ∈ formGroups α, galeLossC C J) + 2 ≤ finrank F C.range ∧
    ∀ X : Finset (Vec 3 F), (∀ x ∈ X, x ≠ 0) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ s : F, x ≠ s • y) →
      ∃ sB sC : Vec 3 F → ℕ,
        (∀ x ∈ X, poleCountAt α B C x ≤ sB x + sC x + 1) ∧
        (∑ x ∈ X, (sB x + 1).choose 2) * 2 ≤
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) *
            (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) +
          (finrank F B.range - 2 - ∑ J ∈ formGroups α, galeLossB B J) + 2 ∧
        (∑ x ∈ X, (sC x + 1).choose 2) * 2 ≤
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) *
            (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) +
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) + 2 :=
  (zorn_graded_pole_bound_eight_detailed α hα B C hFactor hb hc hbc).2

end OctonionRank
