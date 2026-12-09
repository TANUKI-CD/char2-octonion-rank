import OctonionRank.LowerBound.SingularSixCircuitGaleBridge

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

universe u

variable {F : Type u} [Field F]

instance FormGrouping.instFintypeκ {ι : Type*} [Fintype ι] {α : ι → (Fin 3 → F) →ₗ[F] F}
    (FG : FormGrouping α) : Fintype FG.κ := FG.fκ

/-- The seven input coordinates other than the sixth. -/
def sevenCoord : Fin 7 → Fin 8 := ![0,1,2,3,4,5,7]

/-- Extension of seven coordinates by zero in the sixth. -/
def extSeven {R : Type*} [Zero R] (y : Fin 7 → R) : Fin 8 → R := ![y 0,y 1,y 2,y 3,y 4,y 5,0,y 6]

theorem extSeven_add {M : Type*} [AddZeroClass M] (y z : Fin 7 → M) :
    extSeven (y + z) = extSeven y + extSeven z := by
  funext o; fin_cases o <;> simp [extSeven]

theorem extSeven_smul {M : Type*} [AddCommMonoid M] [Module F M] (c : F) (y : Fin 7 → M) :
    extSeven (c • y) = c • extSeven y := by
  funext o; fin_cases o <;> simp [extSeven]

theorem extSeven_eq_sum (y : Fin 7 → F) : extSeven y = ∑ k, y k • (Pi.single (sevenCoord k) 1 : Fin 8 → F) := by
  funext o
  fin_cases o <;> simp [extSeven,sevenCoord,Fin.sum_univ_succ,Pi.single_apply]

/-- The symbolic left multiplication matrix on the canonical three-space. -/
noncomputable def zornSymbolicMatrix : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 3) F) :=
  fun o k => zorn (singularThreeSymbolicInput F) (Pi.single k 1) o

theorem zornSymbolicMatrix_eval (x : Fin 3 → F) (o k : Fin 8) :
    MvPolynomial.eval x (zornSymbolicMatrix o k) =
      zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) (Pi.single k 1) o := by
  rw [canonicalSingularThree_mulVec]
  fin_cases o <;> fin_cases k <;> simp [zornSymbolicMatrix,zorn,singularThreeSymbolicInput,Pi.single_apply]

theorem zornSymbolicMatrix_isHomogeneous (o k : Fin 8) :
    (zornSymbolicMatrix (F := F) o k).IsHomogeneous 1 := by
  fin_cases o <;> fin_cases k <;>
    simp [zornSymbolicMatrix,zorn,singularThreeSymbolicInput,Pi.single_apply] <;>
    first | exact isHomogeneous_X F _ | exact isHomogeneous_zero _ _ _ | exact (isHomogeneous_X F _).neg

theorem zorn_symbolic_mulVec (p : Fin 8 → MvPolynomial (Fin 3) F) :
    zorn (singularThreeSymbolicInput F) p = fun o => ∑ k, zornSymbolicMatrix o k * p k := by
  funext o
  fin_cases o <;> simp [zornSymbolicMatrix,zorn,singularThreeSymbolicInput,Pi.single_apply,
    Fin.sum_univ_succ] <;> ring

section Factorization

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → (Fin 3 → F) →ₗ[F] F}
  (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F) (FG : FormGrouping α)

/-- The normalized second-factor matrix on the seven coordinates other than the sixth. -/
noncomputable def galeBm : Matrix ι (Fin 7) F :=
  fun i k => FG.scale i * B (Pi.single (sevenCoord k) 1) i

/-- The output-factor matrix. -/
noncomputable def galeCm : Matrix (Fin 8) ι F := fun o i => C (Pi.single i 1) o

theorem galeCm_mulVec (v : ι → F) : (galeCm C).mulVec v = C v := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → F) := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hv]
  funext o
  simp [galeCm,Matrix.mulVec,dotProduct,map_sum,Finset.sum_apply,mul_comm]

theorem galeBm_mulVec (y : Fin 7 → F) (i : ι) :
    (galeBm B FG).mulVec y i = FG.scale i * B (extSeven y) i := by
  rw [extSeven_eq_sum,map_sum]
  simp [galeBm,Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum,mul_comm,mul_left_comm]

variable (hFactor : ∀ x : Fin 3 → F, zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) =
  C.comp ((termDiagonal (fun i => α i x)).comp B))

include hFactor in
/-- The normalized pointwise factorization on the seven coordinates. -/
theorem gale_pointwise_factorization (x : Fin 3 → F) (y : Fin 7 → F) :
    (galeCm C).mulVec (fun i => FG.form (FG.g i) x * (galeBm B FG).mulVec y i) =
      zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) (extSeven y) := by
  rw [galeCm_mulVec]
  have h := congrArg (fun L => L (extSeven y)) (hFactor x)
  change zorn _ (extSeven y) = C (fun i => α i x * B (extSeven y) i) at h
  rw [h]
  congr 1
  funext i
  rw [galeBm_mulVec,FG.eq i,LinearMap.smul_apply,smul_eq_mul]
  ring

include hFactor in
/-- The polynomial form of the normalized factorization. -/
theorem gale_polynomial_factorization [Infinite F] (o : Fin 8) (k : Fin 7) :
    ∑ i, MvPolynomial.C (galeCm C o i) * (formPolynomial (FG.form (FG.g i))).1 *
      MvPolynomial.C (galeBm B FG i k) = zornSymbolicMatrix o (sevenCoord k) := by
  apply MvPolynomial.funext
  intro x
  rw [zornSymbolicMatrix_eval]
  have hext : extSeven (Pi.single k 1 : Fin 7 → F) = Pi.single (sevenCoord k) 1 := by
    rw [extSeven_eq_sum]
    simp [Pi.single_apply]
  have h := congrFun (gale_pointwise_factorization B C FG hFactor x (Pi.single k 1)) o
  rw [hext] at h
  rw [← h]
  simp only [map_sum,map_mul,MvPolynomial.eval_C,formPolynomial_eval,Matrix.mulVec,dotProduct,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The linear extension map from seven coordinates. -/
def extSevenLinear : (Fin 7 → F) →ₗ[F] Vec 8 F where
  toFun := extSeven
  map_add' y z := by funext o; fin_cases o <;> simp [extSeven]
  map_smul' c y := by funext o; fin_cases o <;> simp [extSeven]

theorem extSeven_injective : Function.Injective (extSevenLinear (F := F)) := by
  intro y z h
  funext k
  have := congrFun h (sevenCoord k)
  fin_cases k <;> simpa [extSevenLinear,extSeven,sevenCoord] using this

include hFactor in
/-- At a nonzero point the normalized slice kernel on seven coordinates has dimension three. -/
theorem gale_slice_kernel_finrank (x : Fin 3 → F) (hx : x ≠ 0) :
    finrank F (LinearMap.ker ((galeCm C).mulVecLin ∘ₗ
      (termDiagonal (fun i => MvPolynomial.eval x (formPolynomial (FG.form (FG.g i))).1)) ∘ₗ
        (galeBm B FG).mulVecLin)) = 3 := by
  let w := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x
  have hw : w ≠ 0 := by
    intro h
    apply hx
    have he : canonicalSingularThree.mulVec x = 0 := h
    rw [canonicalSingularThree_mulVec] at he
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  have hw0 : zornNorm w = 0 := by
    change zornNorm (canonicalSingularThree.mulVec x) = 0
    rw [canonicalSingularThree_mulVec]; simp [zornNorm]
  let Z := LinearMap.ker (zornLeft w)
  have hZ : finrank F Z = 4 := by
    have h := (zornLeft w).finrank_range_add_finrank_ker
    rw [zornLeft_four_at_null hw hw0,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    change 4 + finrank F Z = 8 at h
    omega
  have he6 : (Pi.single 6 1 : Vec 8 F) ∈ Z := by
    change zorn w (Pi.single 6 1) = 0
    change zorn (canonicalSingularThree.mulVec x) (Pi.single 6 1) = 0
    rw [canonicalSingularThree_mulVec]
    funext o; fin_cases o <;> simp [zorn]
  -- the restriction of the sixth coordinate to `Z`
  let π : Z →ₗ[F] F := (LinearMap.proj (6 : Fin 8)).comp Z.subtype
  have hπ : Function.Surjective π := by
    intro c
    refine ⟨c • ⟨_,he6⟩,?_⟩
    simp [π]
  have hK : finrank F (LinearMap.ker π) = 3 := by
    have h := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hπ,finrank_top,Module.finrank_self,hZ] at h
    omega
  -- the slice kernel is isomorphic to `ker π`
  let S := LinearMap.ker ((galeCm C).mulVecLin ∘ₗ
      (termDiagonal (fun i => MvPolynomial.eval x (formPolynomial (FG.form (FG.g i))).1)) ∘ₗ
        (galeBm B FG).mulVecLin)
  have hmem (y : Fin 7 → F) : y ∈ S ↔ zorn w (extSeven y) = 0 := by
    change (galeCm C).mulVec (fun i => MvPolynomial.eval x (formPolynomial (FG.form (FG.g i))).1 *
      (galeBm B FG).mulVec y i) = 0 ↔ _
    simp only [formPolynomial_eval]
    rw [gale_pointwise_factorization B C FG hFactor x y]
  let φ : S →ₗ[F] LinearMap.ker π :=
    { toFun := fun y => ⟨⟨extSeven y.1,(hmem y.1).mp y.2⟩,by
          change extSeven y.1 6 = 0; simp [extSeven]⟩
      map_add' := fun y z => by ext; simp [extSeven]
      map_smul' := fun c y => by ext; simp [extSeven] }
  have hφ : Function.Bijective φ := by
    constructor
    · intro y z h
      apply Subtype.ext
      apply extSeven_injective
      have := congrArg (fun v : LinearMap.ker π => (v.1.1 : Vec 8 F)) h
      exact this
    · rintro ⟨⟨Y,hY⟩,hY6⟩
      have h6 : Y 6 = 0 := hY6
      let y : Fin 7 → F := fun k => Y (sevenCoord k)
      have hy : extSeven y = Y := by
        funext o; fin_cases o <;> simp [extSeven,y,sevenCoord,h6]
      refine ⟨⟨y,(hmem y).mpr (by rw [hy]; exact hY)⟩,?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hy
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq,hK]

/-- The group forms as degree-one homogeneous polynomials. -/
noncomputable def galeEll : FG.κ → homogeneousSubmodule (Fin 3) F 1 :=
  fun j => @formPolynomial F _ (FG.form j)

include hFactor in
theorem gale_coefficientwise_L_apply [Infinite F] (m : ℕ)
    (y : Fin 7 → homogeneousSubmodule (Fin 3) F m) (o : Fin 8) :
    ((((coefficientwiseMatrixMap (galeCm C)).comp
      ((groupedHomogeneousMultiplication m FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (galeBm B FG)))) y) o).1 =
      ∑ k, zornSymbolicMatrix o (sevenCoord k) * (y k).1 := by
  simp only [LinearMap.comp_apply,coefficientwise_matrix_map_apply,Submodule.coe_sum,
    Submodule.coe_smul]
  simp only [groupedHomogeneousMultiplication,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,coefficientwise_matrix_map_apply]
  simp only [homogeneousLinearMultiplication,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,smul_eq_C_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← gale_polynomial_factorization B C FG hFactor o k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [galeEll]
  ring

include hFactor in
/-- The second-side graded slice kernel has the dimension of the canonical one with the sixth
coordinate removed. -/
theorem gale_second_graded_kernel_dimension [Infinite F] (n : ℕ) (hn : 1 ≤ n) :
    finrank F ((coefficientwiseMatrixMap (galeCm C)).comp
      ((groupedHomogeneousMultiplication n FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (galeBm B FG)))).ker + 5 * (n+1) + (5 - 1) =
      3 * (n+3).choose 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
  let L := (coefficientwiseMatrixMap (galeCm C)).comp
      ((groupedHomogeneousMultiplication (m+1) FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (galeBm B FG)))
  let K := singularThreeGradedKernel (F := F) m false
  have hmemK (p : Fin 8 → homogeneousSubmodule (Fin 3) F (m+1)) :
      p ∈ K ↔ zorn (singularThreeSymbolicInput F) (fun i => (p i).1) = 0 ∧ p 6 = 0 := by
    change (zorn (singularThreeSymbolicInput F) (fun i => (p i).1) = 0 ∧
      p ∈ (LinearMap.proj (6 : Fin 8)).ker) ↔ _
    rw [LinearMap.mem_ker]
    rfl
  have hmemL (y : Fin 7 → homogeneousSubmodule (Fin 3) F (m+1)) :
      y ∈ L.ker ↔ zorn (singularThreeSymbolicInput F) (fun i => (extSeven y i).1) = 0 := by
    rw [LinearMap.mem_ker,zorn_symbolic_mulVec]
    have hsum (o : Fin 8) : ∑ k, zornSymbolicMatrix o k * (extSeven y k).1 =
        ∑ k, zornSymbolicMatrix o (sevenCoord k) * (y k).1 := by
      simp [Fin.sum_univ_succ,extSeven,sevenCoord]
    constructor
    · intro h
      funext o
      have := congrArg Subtype.val (congrFun h o)
      rw [gale_coefficientwise_L_apply B C FG hFactor] at this
      show _ = 0
      rw [hsum]
      simpa using this
    · intro h
      funext o
      apply Subtype.ext
      rw [gale_coefficientwise_L_apply B C FG hFactor,← hsum]
      have := congrFun h o
      simpa using this
  let φ : L.ker →ₗ[F] K :=
    { toFun := fun y => ⟨extSeven y.1,(hmemK _).mpr ⟨(hmemL y.1).mp y.2,by simp [extSeven]⟩⟩
      map_add' := fun y z => Subtype.ext (extSeven_add y.1 z.1)
      map_smul' := fun c y => Subtype.ext (extSeven_smul c y.1) }
  have hφ : Function.Bijective φ := by
    constructor
    · intro y z h
      apply Subtype.ext
      funext k
      have := congrArg (fun v : K => v.1 (sevenCoord k)) h
      fin_cases k <;> simpa [φ,extSeven,sevenCoord] using this
    · rintro ⟨p,hp⟩
      obtain ⟨hz,h6⟩ := (hmemK p).mp hp
      let y : Fin 7 → homogeneousSubmodule (Fin 3) F (m+1) := fun k => p (sevenCoord k)
      have hy : extSeven y = p := by
        funext o; fin_cases o <;> simp [extSeven,y,sevenCoord,h6]
      refine ⟨⟨y,(hmemL y).mpr (by rw [hy]; exact hz)⟩,?_⟩
      apply Subtype.ext
      exact hy
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq]
  have hd := singular_three_graded_kernel_dimension (F := F) m false
  simp only [Bool.false_eq_true,ite_false] at hd
  have p1 : (m+4).choose 2 = (m+3).choose 2 + (m+3) := by
    rw [show m+4 = (m+3)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  have p2 : (m+3).choose 2 = (m+2).choose 2 + (m+2) := by
    rw [show m+3 = (m+2)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  rw [show m + 1 + 3 = m + 4 by ring]
  change finrank F (singularThreeGradedKernel (F := F) m false) + 5 * (m + 1 + 1) + (5 - 1) =
    3 * (m + 4).choose 2
  omega

include hFactor in
theorem gale_coefficientwise_LT_apply [Infinite F] (m : ℕ)
    (z : Fin 8 → homogeneousSubmodule (Fin 3) F m) (k : Fin 7) :
    ((((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication m FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCm C))))) z) k).1 =
      ∑ o, zornSymbolicMatrix o (sevenCoord k) * (z o).1 := by
  simp only [LinearMap.comp_apply,coefficientwise_matrix_map_apply,Submodule.coe_sum,
    Submodule.coe_smul]
  simp only [groupedHomogeneousMultiplication,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,coefficientwise_matrix_map_apply]
  simp only [homogeneousLinearMultiplication,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,smul_eq_C_mul,Finset.mul_sum,Finset.sum_mul,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [← gale_polynomial_factorization B C FG hFactor o k,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [galeEll]
  ring

include hFactor in
/-- The output-side graded slice kernel when the output factors span all eight dimensions. -/
theorem gale_output_graded_kernel_dimension [Infinite F] (n : ℕ) (hn : 1 ≤ n) :
    finrank F ((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication n FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCm C))))).ker + 6 * (n+1) + (6 - 1) =
      4 * (n+3).choose 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
  have hEq : ((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication (m+1) FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCm C))))).ker = transposeGradedKernel (F := F) m := by
    ext z
    rw [LinearMap.mem_ker]
    have hcol (k : Fin 7) := gale_coefficientwise_LT_apply B C FG hFactor (m+1) z k
    have e (k : Fin 7) : ∑ o, zornSymbolicMatrix o (sevenCoord k) * (z o).1 =
        match k with
        | 0 => X 0 * (z 0).1 | 1 => X 0 * (z 1).1 - X 2 * (z 6).1 | 2 => X 0 * (z 2).1 + X 1 * (z 6).1
        | 3 => X 0 * (z 3).1 + X 2 * (z 4).1 - X 1 * (z 5).1 | 4 => X 1 * (z 0).1
        | 5 => X 2 * (z 0).1 | 6 => X 1 * (z 1).1 + X 2 * (z 2).1 := by
      fin_cases k <;> simp [zornSymbolicMatrix,zorn,singularThreeSymbolicInput,Pi.single_apply,
        Fin.sum_univ_succ,sevenCoord] <;> ring
    have hzero : (∀ k, ((((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication (m+1) FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCm C))))) z) k).1 = 0) ↔
        (((coefficientwiseMatrixMap (Matrix.transpose (galeBm B FG))).comp
      ((groupedHomogeneousMultiplication (m+1) FG.g (galeEll FG)).comp
        (coefficientwiseMatrixMap (Matrix.transpose (galeCm C))))) z) = 0 := by
      constructor
      · intro h; funext k; exact Subtype.ext (h k)
      · intro h k; rw [h]; rfl
    rw [← hzero]
    simp only [hcol,e]
    change _ ↔ (z 0).1 = 0 ∧ _
    constructor
    · intro h
      have h0 := h 0
      simp only at h0
      have hz0 : (z 0).1 = 0 := (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)
      exact ⟨hz0,h 1,h 2,h 6,h 3⟩
    · rintro ⟨h0,h1,h2,h7,h3⟩ k
      fin_cases k <;> simp [h0] <;> assumption
  rw [hEq]
  have hd := transpose_graded_kernel_dimension (F := F) m
  have p1 : (m+4).choose 2 = (m+3).choose 2 + (m+3) := by
    rw [show m+4 = (m+3)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  have p2 : (m+3).choose 2 = (m+2).choose 2 + (m+2) := by
    rw [show m+3 = (m+2)+1 by ring,Nat.choose_succ_succ',Nat.choose_one_right]; ring
  rw [show m + 1 + 3 = m + 4 by ring]
  omega

include hFactor in
/-- The residue inclusion: a `G`-relation supported on a group is the restriction of a relation of
the output factors. This is the derivative identity at a point of the group line. -/
theorem gale_residue_inclusion [Infinite F] {τ η : Type*} [Fintype τ] [Fintype η]
    (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (hExact : LinearMap.range (galeBm B FG).mulVecLin = LinearMap.ker G.mulVecLin)
    (hFm : LinearMap.range Fm.mulVecLin = LinearMap.ker (galeCm C).mulVecLin) (j : FG.κ) :
    LinearMap.ker (Matrix.submatrix G id (fun i : labelGroup FG.g j => i.1)).mulVecLin ≤
      LinearMap.range (Matrix.submatrix Fm (fun i : labelGroup FG.g j => i.1) id).mulVecLin := by
  intro u hu
  have hu' : (Matrix.submatrix G id (fun i : labelGroup FG.g j => i.1)).mulVec u = 0 := hu
  let ue : ι → F := fun i => if h : i ∈ labelGroup FG.g j then u ⟨i,h⟩ else 0
  have hue : G.mulVec ue = 0 := by
    funext t
    have := congrFun hu' t
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id,Pi.zero_apply] at this ⊢
    rw [← this,← Finset.sum_subset (Finset.subset_univ (labelGroup FG.g j))]
    · rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro i _
      simp [ue,i.2]
    · intro i _ hi; simp [ue,hi]
  obtain ⟨y,hy⟩ : ue ∈ LinearMap.range (galeBm B FG).mulVecLin := by rw [hExact]; exact hue
  change (galeBm B FG).mulVec y = ue at hy
  -- a point on the group line, off the other lines
  obtain ⟨x0,hx0,hroot⟩ := generic_kernel_point_avoiding_other_linear_forms
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; decide) FG.form FG.form_ne FG.sep j
  obtain ⟨x1,hx1⟩ : ∃ x1, FG.form j x1 = 1 := by
    obtain ⟨v,hv⟩ : ∃ v, FG.form j v ≠ 0 := by
      by_contra h; push Not at h; exact FG.form_ne j (LinearMap.ext h)
    exact ⟨(FG.form j v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩
  have hgrp (i : ι) : i ∈ labelGroup FG.g j ↔ FG.g i = j := by simp [labelGroup]
  -- the slice at `x0` kills `extSeven y`
  have hslice : zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x0) (extSeven y) = 0 := by
    rw [← gale_pointwise_factorization B C FG hFactor x0 y]
    have : (fun i => FG.form (FG.g i) x0 * (galeBm B FG).mulVec y i) = 0 := by
      funext i
      rw [hy]
      by_cases hi : i ∈ labelGroup FG.g j
      · rw [(hroot (FG.g i)).mpr ((hgrp i).mp hi),zero_mul]; rfl
      · simp [ue,hi]
    rw [this,Matrix.mulVec_zero]
  let w0 := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x0
  let w1 := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x1
  have hw0 : w0 ≠ 0 := by
    intro h; apply hx0
    have he : canonicalSingularThree.mulVec x0 = 0 := h
    rw [canonicalSingularThree_mulVec] at he
    funext i; fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  have hw00 : zornNorm w0 = 0 := by
    change zornNorm (canonicalSingularThree.mulVec x0) = 0
    rw [canonicalSingularThree_mulVec]; simp [zornNorm]
  have hpol : zornPolar w0 w1 = 0 := by
    change zornPolar (canonicalSingularThree.mulVec x0) (canonicalSingularThree.mulVec x1) = 0
    rw [canonicalSingularThree_mulVec,canonicalSingularThree_mulVec]; simp [zornPolar]
  obtain ⟨Y,hY⟩ := zorn_null_slice_derivative_maps_kernel_into_image w0 w1 hw0 hw00 hpol _ hslice
  change zorn w0 Y = zorn w1 (extSeven y) at hY
  let y' : Fin 7 → F := fun k => Y (sevenCoord k)
  have hY' : zorn w0 Y = zorn w0 (extSeven y') := by
    have hdec : Y = extSeven y' + Y 6 • (Pi.single 6 1 : Vec 8 F) := by
      funext o; fin_cases o <;> simp [extSeven,y',sevenCoord]
    conv_lhs => rw [hdec]
    rw [zorn_add_right,zorn_smul_right]
    have : zorn w0 (Pi.single 6 1) = 0 := by
      change zorn (canonicalSingularThree.mulVec x0) (Pi.single 6 1) = 0
      rw [canonicalSingularThree_mulVec]; funext o; fin_cases o <;> simp [zorn]
    rw [this,smul_zero,add_zero]
  rw [hY',← gale_pointwise_factorization B C FG hFactor x0 y',
    ← gale_pointwise_factorization B C FG hFactor x1 y] at hY
  have hx1u : (fun i => FG.form (FG.g i) x1 * (galeBm B FG).mulVec y i) = ue := by
    funext i
    rw [hy]
    by_cases hi : i ∈ labelGroup FG.g j
    · rw [(hgrp i).mp hi,hx1,one_mul]
    · simp [ue,hi]
  rw [hx1u] at hY
  let v := ue - (fun i => FG.form (FG.g i) x0 * (galeBm B FG).mulVec y' i)
  have hv : v ∈ LinearMap.ker (galeCm C).mulVecLin := by
    change (galeCm C).mulVec v = 0
    rw [Matrix.mulVec_sub,hY,sub_self]
  rw [← hFm] at hv
  obtain ⟨wv,hwv⟩ := hv
  refine ⟨wv,?_⟩
  funext i
  change (Matrix.submatrix Fm (fun i : labelGroup FG.g j => i.1) id).mulVec wv i = u i
  have := congrFun hwv i.1
  change Fm.mulVec wv i.1 = v i.1 at this
  simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id] at this ⊢
  rw [this]
  simp [v,ue,i.2,(hroot (FG.g i.1)).mpr ((hgrp i.1).mp i.2)]

end Factorization

end OctonionRank
