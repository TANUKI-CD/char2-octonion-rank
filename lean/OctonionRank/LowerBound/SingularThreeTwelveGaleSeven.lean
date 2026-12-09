import OctonionRank.LowerBound.SingularSixCircuitGalePoleProof
import OctonionRank.LowerBound.SingularThreeTwelveGaleSetup

/-! The graded pole bound when the output factors span seven dimensions. Then every output factor
has vanishing seventh coordinate. The output matrix is cut to its first seven rows. The
transposed graded kernel loses its free seventh coordinate. Otherwise the argument is the one for
eight output dimensions. Together with that case this gives `ZornGradedPoleBound`. -/

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

universe u

variable {F : Type u} [Field F]

/-- The first seven output coordinates. -/
def outCoordSeven : Fin 7 → Fin 8 := ![0,1,2,3,4,5,6]

theorem stt_sum_fin_eight_split {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ k, f k = ∑ o : Fin 7, f (outCoordSeven o) + f 7 := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_seven]; rfl

/-- Extension of seven coordinates by an eighth. -/
def sttExtSeven {M : Type*} (z : Fin 7 → M) (r : M) : Fin 8 → M := ![z 0, z 1, z 2, z 3, z 4, z 5, z 6, r]

theorem sttExtSeven_out {M : Type*} (z : Fin 7 → M) (r : M) (o : Fin 7) :
    sttExtSeven z r (outCoordSeven o) = z o := by
  fin_cases o <;> rfl

theorem sttExtSeven_seven {M : Type*} (z : Fin 7 → M) (r : M) : sttExtSeven z r 7 = r := rfl

theorem sttExtSeven_eta {M : Type*} (p : Fin 8 → M) :
    sttExtSeven (fun o => p (outCoordSeven o)) (p 7) = p := by
  funext i; fin_cases i <;> rfl

theorem sttExtSeven_add {M : Type*} [Add M] (z z' : Fin 7 → M) (r r' : M) :
    sttExtSeven (z + z') (r + r') = sttExtSeven z r + sttExtSeven z' r' := by
  funext i; fin_cases i <;> rfl

theorem sttExtSeven_smul {M : Type*} [SMul F M] (c : F) (z : Fin 7 → M) (r : M) :
    sttExtSeven (c • z) (c • r) = c • sttExtSeven z r := by
  funext i; fin_cases i <;> rfl

section Seven

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → (Fin 3 → F) →ₗ[F] F}
  (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F) (FG : FormGrouping α)
  (hFactor : ∀ x : Fin 3 → F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
    C.comp ((termDiagonal (fun i => α i x)).comp B))

/-- The output-factor matrix cut to its first seven rows. -/
noncomputable def galeCmSeven : Matrix (Fin 7) ι F := fun o i => C (Pi.single i 1) (outCoordSeven o)

theorem galeCmSeven_mulVec (v : ι → F) (o : Fin 7) :
    (galeCmSeven C).mulVec v o = C v (outCoordSeven o) := by
  rw [← galeCm_mulVec C v]; rfl

theorem stt_dot_output_eq_zero {ζ : Vec 8 F} (hζ : outputEvaluation C ζ = 0) (u : ι → F) :
    dot (C u) ζ = 0 := by
  rw [← galeCm_mulVec C u]
  have h0 : ∀ i, ∑ k, C (Pi.single i 1) k * ζ k = 0 := fun i => by
    have := congrFun hζ i
    simpa [outputEvaluation, dot] using this
  simp only [dot, Matrix.mulVec, dotProduct, galeCm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have : ∑ k, C (Pi.single i 1) k * u i * ζ k = u i * ∑ k, C (Pi.single i 1) k * ζ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [this, h0 i, mul_zero]

include hFactor in
/-- With seven output dimensions every output factor has vanishing seventh coordinate. -/
theorem gale_output_seven_zero (hc : finrank F (LinearMap.range C) = 7) (v : ι → F) :
    C v 7 = 0 := by
  have hOE : outputEvaluation C = (Matrix.transpose (galeCm C)).mulVecLin :=
    LinearMap.ext (outputEvaluation_eq_transpose C)
  have hr : finrank F (LinearMap.range (outputEvaluation C)) = 7 := by
    have := Matrix.rank_transpose (galeCm C)
    rw [Matrix.rank, Matrix.rank] at this
    rw [hOE, this, galeCm_range, hc]
  have h := (outputEvaluation C).finrank_range_add_finrank_ker
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hk : LinearMap.ker (outputEvaluation C) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h; omega
  obtain ⟨ζ, hζ, hζ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hζ' : outputEvaluation C ζ = 0 := hζ
  have hann := canonical_output_annihilator ζ (by
    rintro _ ⟨x, rfl⟩ y
    have := congrArg (fun L => L y) (hFactor x)
    change zorn _ y = C (fun i => α i x * B y i) at this
    change dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) y) ζ = 0
    rw [this]
    exact stt_dot_output_eq_zero C hζ' _)
  have h7 : ζ 7 ≠ 0 := by
    intro h; apply hζ0; rw [hann, h, zero_smul]
  have hd := stt_dot_output_eq_zero C hζ' v
  rw [hann] at hd
  simp only [dot, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hd
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
  exact (mul_eq_zero.mp hd).resolve_right h7

variable {C}

theorem galeCmSeven_ker (h7 : ∀ v, C v 7 = 0) :
    LinearMap.ker (galeCmSeven C).mulVecLin = LinearMap.ker (galeCm C).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, galeCm_mulVec]
  constructor
  · intro h
    have e (o : Fin 7) : C v (outCoordSeven o) = 0 := by
      rw [← galeCmSeven_mulVec]; exact congrFun h o
    funext k
    fin_cases k
    · exact e 0
    · exact e 1
    · exact e 2
    · exact e 3
    · exact e 4
    · exact e 5
    · exact e 6
    · exact h7 v
  · intro h; funext o; rw [galeCmSeven_mulVec, h]; rfl

theorem outputEvaluation_seven (h7 : ∀ v, C v 7 = 0) (z : Vec 8 F) (i : ι) :
    outputEvaluation C z i =
      (Matrix.transpose (galeCmSeven C)).mulVec (fun o => z (outCoordSeven o)) i := by
  change dot (C (Pi.single i 1)) z = _
  unfold dot
  rw [stt_sum_fin_eight_split, h7, zero_mul, add_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, galeCmSeven]

theorem outputEvaluation_range_seven (h7 : ∀ v, C v 7 = 0) :
    LinearMap.range (outputEvaluation C) =
      LinearMap.range (Matrix.transpose (galeCmSeven C)).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨fun o => z (outCoordSeven o), funext fun i => (outputEvaluation_seven h7 z i).symm⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨![w 0, w 1, w 2, w 3, w 4, w 5, w 6, 0], funext fun i => ?_⟩
    rw [outputEvaluation_seven h7]
    congr 1
    funext o; fin_cases o <;> rfl

variable (C)

include hFactor in
theorem gale_polynomial_factorization_seven [Infinite F] (o k : Fin 7) :
    ∑ i, MvPolynomial.C (galeCmSeven C o i) * (formPolynomial (FG.form (FG.g i))).1 *
      MvPolynomial.C (galeBm B FG i k) = zornSymbolicMatrix (outCoordSeven o) (sevenCoord k) :=
  gale_polynomial_factorization B C FG hFactor (outCoordSeven o) k

include hFactor in
theorem gale_coefficientwise_LT_apply_seven [Infinite F] (m : ℕ)
    (z : Fin 7 → homogeneousSubmodule (Fin 3) F m) (k : Fin 7) :
    ((((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication m FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCmSeven C))))) z) k).1 =
      ∑ o, zornSymbolicMatrix (outCoordSeven o) (sevenCoord k) * (z o).1 := by
  simp only [LinearMap.comp_apply,coefficientwise_matrix_map_apply,Submodule.coe_sum,
    Submodule.coe_smul]
  simp only [groupedHomogeneousMultiplication,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,coefficientwise_matrix_map_apply]
  simp only [homogeneousLinearMultiplication,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,smul_eq_C_mul,Finset.mul_sum,Finset.sum_mul,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [← gale_polynomial_factorization_seven B C FG hFactor o k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [galeEll]
  ring

include hFactor in
/-- The output-side graded slice kernel with seven output rows: the transposed graded kernel
without its free seventh coordinate. -/
theorem gale_output_graded_kernel_dimension_seven [Infinite F] (n : ℕ) (hn : 1 ≤ n) :
    finrank F ((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication n FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCmSeven C))))).ker + 5 * (n+1) + (5 - 1) =
      3 * (n+3).choose 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
  set L := (coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication (m+1) FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCmSeven C)))) with hL
  let H := homogeneousSubmodule (Fin 3) F (m+1)
  have hmemL (z : Fin 7 → H) : z ∈ L.ker ↔ ((z 0).1 = 0 ∧ X 0 * (z 1).1 - X 2 * (z 6).1 = 0 ∧
      X 0 * (z 2).1 + X 1 * (z 6).1 = 0 ∧ X 1 * (z 1).1 + X 2 * (z 2).1 = 0 ∧
      X 0 * (z 3).1 + X 2 * (z 4).1 - X 1 * (z 5).1 = 0) := by
    rw [LinearMap.mem_ker]
    have hcol (k : Fin 7) := gale_coefficientwise_LT_apply_seven B C FG hFactor (m+1) z k
    have e (k : Fin 7) : ∑ o, zornSymbolicMatrix (outCoordSeven o) (sevenCoord k) * (z o).1 =
        match k with
        | 0 => X 0 * (z 0).1 | 1 => X 0 * (z 1).1 - X 2 * (z 6).1 | 2 => X 0 * (z 2).1 + X 1 * (z 6).1
        | 3 => X 0 * (z 3).1 + X 2 * (z 4).1 - X 1 * (z 5).1 | 4 => X 1 * (z 0).1
        | 5 => X 2 * (z 0).1 | 6 => X 1 * (z 1).1 + X 2 * (z 2).1 := by
      fin_cases k <;> simp [zornSymbolicMatrix,zorn,singularThreeSymbolicInput,
        Fin.sum_univ_succ,sevenCoord,outCoordSeven] <;> ring
    have hzero : (∀ k, (L z k).1 = 0) ↔ L z = 0 := by
      constructor
      · intro h; funext k; exact Subtype.ext (h k)
      · intro h k; rw [h]; rfl
    rw [← hzero, hL]
    simp only [hcol,e]
    constructor
    · intro h
      have h0 := h 0
      have hz0 : (z 0).1 = 0 := (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)
      exact ⟨hz0,h 1,h 2,h 6,h 3⟩
    · rintro ⟨h0,h1,h2,h6,h3⟩ k
      fin_cases k <;> simp [h0] <;> assumption
  have hFH : Module.Finite F H := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (m+1))
  obtain ⟨φ, hφdef⟩ : ∃ φ : L.ker × H →ₗ[F] transposeGradedKernel (F := F) m,
      ∀ zr, (φ zr).1 = sttExtSeven zr.1.1 zr.2 :=
    ⟨{ toFun := fun zr => ⟨sttExtSeven zr.1.1 zr.2, by
          obtain ⟨a, b, c, d, e⟩ := (hmemL zr.1.1).mp zr.1.2
          exact ⟨a, b, c, d, e⟩⟩
       map_add' := fun a b => Subtype.ext (sttExtSeven_add _ _ _ _)
       map_smul' := fun c a => Subtype.ext (sttExtSeven_smul c _ _) }, fun _ => rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h := congrArg (fun p : transposeGradedKernel (F := F) m => p.1) hab
      simp only [hφdef] at h
      apply Prod.ext
      · apply Subtype.ext
        funext o
        have := congrFun h (outCoordSeven o)
        rwa [sttExtSeven_out, sttExtSeven_out] at this
      · have := congrFun h 7
        rwa [sttExtSeven_seven, sttExtSeven_seven] at this
    · rintro ⟨p, hp⟩
      obtain ⟨a, b, c, d, e⟩ := hp
      refine ⟨(⟨fun o => p (outCoordSeven o), (hmemL _).mpr ⟨a, b, c, d, e⟩⟩, p 7), ?_⟩
      apply Subtype.ext
      rw [hφdef]
      exact sttExtSeven_eta p
  have hEq := (LinearEquiv.ofBijective φ hφ).finrank_eq
  have : Module.Finite F L.ker := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Free F L.ker := Module.Free.of_divisionRing F L.ker
  rw [Module.finrank_prod] at hEq
  have hH : finrank F H = (m+3).choose 2 := by
    rw [ternary_homogeneous_polynomial_dimension]
  have hd := transpose_graded_kernel_dimension (F := F) m
  have p1 : (m+4).choose 2 = (m+3).choose 2 + (m+3) := by
    rw [show m+4 = (m+3)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  have p2 : (m+3).choose 2 = (m+2).choose 2 + (m+2) := by
    rw [show m+3 = (m+2)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  rw [show m + 1 + 3 = m + 4 by ring]
  omega

end Seven

/-- The graded pole bound when the output factors span seven dimensions. -/
theorem stt_zorn_graded_pole_bound_seven [Infinite F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ι → Vec 3 F →ₗ[F] F) (hα : ∀ i, α i ≠ 0)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
      C.comp ((termDiagonal (fun i => α i x)).comp B))
    (hb : finrank F B.range = 7) (hc : finrank F C.range = 7)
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
          (finrank F C.range - 2 - ∑ J ∈ formGroups α, galeLossC C J) + 2 := by
  have FG : FormGrouping α := Classical.choice (exists_formGrouping α hα)
  have hcard : Fintype.card ι = 11 := by omega
  have h7 := gale_output_seven_zero B C hFactor hc
  let Bm := galeBm B FG
  let Cm := galeCmSeven C
  have hBmInj := galeBm_injective B C FG hFactor hb
  have hBmRange := galeBm_range_eq B C FG hFactor hb
  have hCmKer : LinearMap.ker Cm.mulVecLin = LinearMap.ker (galeCm C).mulVecLin := galeCmSeven_ker h7
  have hCmRange : finrank F (LinearMap.range Cm.mulVecLin) = 7 := by
    have h1 := Cm.mulVecLin.finrank_range_add_finrank_ker
    have h2 := (galeCm C).mulVecLin.finrank_range_add_finrank_ker
    rw [galeCm_range, hc] at h2
    rw [hCmKer] at h1
    omega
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
  have hp4 : p = 4 := by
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
  subst hp4 hq4
  have hFr8 : LinearMap.range Fm.mulVecLin = LinearMap.ker (galeCm C).mulVecLin := hFr.trans hCmKer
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
    rw [LinearMap.ker_comp, hCmKer, ← LinearMap.ker_comp]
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
  have hLg (n : ℕ) (hn : 1 ≤ n) : finrank F ((coefficientwiseMatrixMap Cm).comp
      ((groupedHomogeneousMultiplication n FG.g ell).comp (coefficientwiseMatrixMap Bm))).ker +
        5 * (n+1) + (5 - 1) = 3 * (n+3).choose 2 := by
    have hk : ((coefficientwiseMatrixMap Cm).comp
        ((groupedHomogeneousMultiplication n FG.g ell).comp (coefficientwiseMatrixMap Bm))).ker =
        ((coefficientwiseMatrixMap (galeCm C)).comp
        ((groupedHomogeneousMultiplication n FG.g ell).comp (coefficientwiseMatrixMap Bm))).ker := by
      ext y
      simp only [LinearMap.mem_ker, LinearMap.comp_apply]
      set w := (groupedHomogeneousMultiplication n FG.g ell) (coefficientwiseMatrixMap Bm y)
      have hrow (o : Fin 7) : coefficientwiseMatrixMap Cm w o =
          coefficientwiseMatrixMap (galeCm C) w (outCoordSeven o) := by
        apply Subtype.ext
        simp only [coefficientwise_matrix_map_apply]
        rfl
      have hlast : coefficientwiseMatrixMap (galeCm C) w 7 = 0 := by
        apply Subtype.ext
        simp only [coefficientwise_matrix_map_apply]
        have : ∀ i, galeCm C 7 i = 0 := fun i => h7 _
        simp [this]
      constructor
      · intro hz
        have e (o : Fin 7) : coefficientwiseMatrixMap (galeCm C) w (outCoordSeven o) = 0 := by
          rw [← hrow, hz]; rfl
        funext k
        fin_cases k
        · exact e 0
        · exact e 1
        · exact e 2
        · exact e 3
        · exact e 4
        · exact e 5
        · exact e 6
        · exact hlast
      · intro hz
        funext o
        rw [hrow, hz]; rfl
    rw [hk]
    exact gale_second_graded_kernel_dimension B C FG hFactor n hn
  obtain ⟨e₁,e₂,hQq,hQf,hPole,-,c0,hc0,hhform⟩ := gale_degree_assembly FG.g ell hPrime hDistinct Bm Cm G Fm
    hExact hExactT hFi hGT hCF hGB (fun j => gale_residue_inclusion B C FG hFactor G Fm hExact hFr8 j)
    h f q dh df dq hh0 hhH hfH hqH hfP hqP hDeg hEq 5 5 3 3 (by norm_num) (by norm_num) hκ
    (by omega) (by simp) (by simp) hLg
    (fun n hn => gale_output_graded_kernel_dimension_seven B C FG hFactor n hn)
  -- translations of the defects
  have hLB (j : FG.κ) : galeLossB B (labelGroup FG.g j) = galeGroupLossG FG.g G j := by
    rw [galeLossB,← finrank_map_diagonal_inf_supported FG.scale FG.scale_ne,← hBmRange,hExact,
      finrank_ker_inf_supported]
    rfl
  have hOE : LinearMap.range (outputEvaluation C) =
      LinearMap.range (Matrix.transpose Cm).mulVecLin := outputEvaluation_range_seven h7
  have hLC (j : FG.κ) : galeLossC C (labelGroup FG.g j) = galeGroupLossF FG.g Fm j := by
    rw [galeLossC,hOE,hExactT,finrank_ker_inf_supported]
    rfl
  have hSumB : ∑ J ∈ formGroups α, galeLossB B J = ∑ j, galeGroupLossG FG.g G j := by
    rw [sum_formGroups FG]; exact Finset.sum_congr rfl (fun j _ => hLB j)
  have hSumC : ∑ J ∈ formGroups α, galeLossC C J = ∑ j, galeGroupLossF FG.g Fm j := by
    rw [sum_formGroups FG]; exact Finset.sum_congr rfl (fun j _ => hLC j)
  refine ⟨by rw [hSumB,hb]; omega,by rw [hSumC,hc]; omega,fun X hX0 hNP => ?_⟩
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
  · rw [hc,hSumC,show 7 - 2 - ∑ j, galeGroupLossF FG.g Fm j = df by omega,mul_comm]
    rw [← Finset.sum_coe_sort X]
    simpa [dif_pos] using hjf

/-- The graded pole bound, combining seven and eight output dimensions. -/
theorem stt_zorn_graded_pole_bound [Infinite F] : ZornGradedPoleBound F := by
  intro ι _ _ α hα B C hFactor hb hc hbc
  have hc8 : finrank F C.range ≤ 8 := by
    have := Submodule.finrank_le (LinearMap.range C)
    simpa using this
  rcases (show finrank F C.range = 7 ∨ finrank F C.range = 8 by omega) with h | h
  · exact stt_zorn_graded_pole_bound_seven α hα B C hFactor hb h hbc
  · exact zorn_graded_pole_bound_eight α hα B C hFactor hb h hbc

end OctonionRank
