import OctonionRank.LowerBound.SmoothConicFrame
import OctonionRank.LowerBound.RadicalSchurJets
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem finrank_composite_through_dual_coannihilator
    {V U W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (P : U →ₗ[F] V) (Q : V →ₗ[F] W) (Z : Submodule F (Dual F V))
    (hP : P.range = Z.dualCoannihilator) :
    let Pair := (Z.subtype.dualMap.comp (Dual.eval F V)).domRestrict Q.ker
    finrank F (Q.comp P).range + finrank F Q.ker + finrank F Z =
      finrank F V + finrank F Pair.range := by
  let Pair := (Z.subtype.dualMap.comp (Dual.eval F V)).domRestrict Q.ker
  let I := Q.ker ⊓ P.range
  let S := Q.domRestrict P.range
  have hSker : S.ker = I.comap P.range.subtype := by
    ext y
    change Q y = 0 ↔ (y : V) ∈ I
    exact ⟨fun h => ⟨h,y.2⟩,fun h => h.1⟩
  have hEker : Pair.ker = I.comap Q.ker.subtype := by
    ext y
    rw [LinearMap.mem_ker]
    change Pair y = 0 ↔ (y : V) ∈ I
    constructor
    · intro hy
      refine ⟨y.2,?_⟩
      rw [hP]
      change (y : V) ∈ Z.dualCoannihilator
      apply (Submodule.mem_dualCoannihilator (y : V)).mpr
      intro f hf
      exact LinearMap.congr_fun hy ⟨f,hf⟩
    · rintro ⟨_,hy⟩
      rw [hP] at hy
      change (y : V) ∈ Z.dualCoannihilator at hy
      apply LinearMap.ext
      intro f
      exact (Submodule.mem_dualCoannihilator (y : V)).mp hy f.1 f.2
  have hSk : finrank F S.ker = finrank F I := by
    rw [hSker]
    exact (Submodule.comapSubtypeEquivOfLe (show I ≤ P.range from inf_le_right)).finrank_eq
  have hEk : finrank F Pair.ker = finrank F I := by
    rw [hEker]
    exact (Submodule.comapSubtypeEquivOfLe (show I ≤ Q.ker from inf_le_left)).finrank_eq
  have hSr : S.range = (Q.comp P).range := by
    change (Q.domRestrict P.range).range = _
    rw [LinearMap.range_domRestrict,LinearMap.range_comp]
  have hDimS := S.finrank_range_add_finrank_ker
  have hDimE := Pair.finrank_range_add_finrank_ker
  have hDimP := Subspace.finrank_add_finrank_dualCoannihilator_eq Z
  rw [hSr,hSk,hP] at hDimS
  rw [hEk] at hDimE
  change _ = finrank F Q.ker at hDimE
  change _ = finrank F V + finrank F Pair.range
  omega

theorem reducible_radical_rank_count
    (k dB dC e u ell : ℕ) (hLoss : k ≤ dB+dC)
    (heB : e ≤ dB) (heC : e ≤ dC)
    (hEll : ell + dB + dC = 4 + e)
    (hU : u + 4 = ell + k) (hPolar : ell ≤ 2*u) :
    3 ≤ k ∧ (k = 3 → u = 1) := by omega

theorem reducible_radical_rank_count_of_opposing_bounds
    (k dB dC u ell : ℕ) (hLoss : k ≤ dB+dC)
    (hLeft : ell+dB ≤ 4) (hRight : ell+dC ≤ 4)
    (hOrder : u+4 = ell+k) (hPolar : ell ≤ 2*u) :
    3 ≤ k ∧ (k = 3 → u = 1 ∧ ell = 2) := by omega

theorem finrank_composite_le_subspace_dimension_sub_kernel
    {A B C : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [Module.Finite F B]
    (P : A →ₗ[F] B) (Q : B →ₗ[F] C) (V Y : Submodule F B)
    (hP : P.range ≤ V) (hYV : Y ≤ V) (hYQ : Y ≤ Q.ker) :
    finrank F (Q.comp P).range + finrank F Y ≤ finrank F V := by
  let P' := P.codRestrict V (fun a => hP (LinearMap.mem_range_self _ a))
  let Q' := Q.domRestrict V
  let Y' := Y.comap V.subtype
  have hComp : Q.comp P = Q'.comp P' := rfl
  have hY' : Y' ≤ Q'.ker := fun _ hy => hYQ hy
  have hr := Submodule.finrank_mono (LinearMap.range_comp_le_range P' Q')
  have hk := Submodule.finrank_mono hY'
  have he : finrank F Y' = finrank F Y := (Submodule.comapSubtypeEquivOfLe hYV).finrank_eq
  have hDim := Q'.finrank_range_add_finrank_ker
  rw [← hComp] at hr
  rw [he] at hk
  omega

theorem polarized_sandwich_rank_bound
    {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W]
    (K R : End F V) (T : W →ₗ[F] End F V) (A : W → End F V) (N : W → F)
    (p q : W) (hPolar : N (p+q) - N p - N q ≠ 0)
    (hAdd : A (p+q) = A p + A q)
    (hp : A p - T p*K*T p = N p • R)
    (hq : A q - T q*K*T q = N q • R)
    (hpq : A (p+q) - T (p+q)*K*T (p+q) = N (p+q) • R) :
    finrank F R.range ≤ 2 * finrank F K.range := by
  let B := T p*K*T q
  let C := T q*K*T p
  have hCross : (N (p+q) - N p - N q) • R = -(B+C) := by
    rw [sub_smul,sub_smul,← hpq,← hp,← hq,hAdd,map_add]
    change _ = -(T p*K*T q + T q*K*T p)
    noncomm_ring
  have hDim : R.range = (B+C).range := by
    rw [← LinearMap.range_smul R _ hPolar,hCross,← neg_one_smul F,
      LinearMap.range_smul _ _ (neg_ne_zero.mpr one_ne_zero)]
  have hB : finrank F B.range ≤ finrank F K.range := finrank_end_product_le_middle _ _ _
  have hC : finrank F C.range ≤ finrank F K.range := finrank_end_product_le_middle _ _ _
  have hSum := finrank_end_sum_le_sum B C
  rw [hDim]
  omega

theorem polarized_matrix_sandwich_rank_bound
    {n W : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module F W]
    (K R : Matrix n n F) (T : W →ₗ[F] Matrix n n F) (A : W → Matrix n n F) (N : W → F)
    (p q : W) (hPolar : N (p+q) - N p - N q ≠ 0)
    (hAdd : A (p+q) = A p + A q)
    (hp : A p - T p*K*T p = N p • R)
    (hq : A q - T q*K*T q = N q • R)
    (hpq : A (p+q) - T (p+q)*K*T (p+q) = N (p+q) • R) :
    finrank F R.mulVecLin.range ≤ 2 * finrank F K.mulVecLin.range := by
  let M := Matrix.toLin' (m := n) (n := n) (R := F)
  have transfer (x : W) (hx : A x - T x*K*T x = N x • R) :
      M (A x) - M (T x)*M K*M (T x) = N x • M R := by
    have h := congrArg M hx
    simpa only [M,map_sub,Matrix.toLin'_mul,map_smul,Module.End.mul_eq_comp] using h
  exact polarized_sandwich_rank_bound (M K) (M R) (M.toLinearMap.comp T) (fun x => M (A x)) N p q
    hPolar (by rw [hAdd,map_add]) (transfer p hp) (transfer q hq) (transfer (p+q) hpq)

theorem zorn_reducible_frame_regular_direction_triple [CharP F 2] [Infinite F]
    (p q : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1) :
    ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧
      zornNorm (p+q) ≠ 0 ∧ zornNorm (s • p + t • q) ≠ 0 ∧
      zornNorm ((p+q)+(s • p + t • q)) ≠ 0 ∧ zornPolar (p+q) (s • p + t • q) ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset ({0,1} : Finset F)
  have hs0 : s ≠ 0 := fun he => hs (by simp [he])
  have hs1 : s ≠ 1 := fun he => hs (by simp [he])
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have ha (x y : F) : zornNorm (x • p + y • q) = x*y := by
    rw [zornNorm_add,zornNorm_smul,zornNorm_smul,hp,hq,mul_zero,mul_zero,zero_add,zero_add,
      zornPolar_smul_left,zornPolar_smul_right,hpq,mul_one]
  have hs' : 1+s ≠ 0 := by
    intro h
    apply hs1
    have e : s-1 = 0 := by linear_combination h-hTwo
    exact sub_eq_zero.mp e
  have hs'' : 1+s^2 ≠ 0 := by
    have e : 1+s^2 = (1+s)^2 := by linear_combination -s*hTwo
    rw [e]
    exact pow_ne_zero 2 hs'
  have hAlt (x : Vec 8 F) : zornPolar x x = 0 := by
    rw [zornPolar_self,hTwo,zero_mul]
  refine ⟨s,s^2,hs0,pow_ne_zero 2 hs0,?_,?_,?_,?_⟩
  · rw [zornNorm_add,hp,hq,hpq,zero_add,zero_add]
    exact one_ne_zero
  · rw [ha]
    exact mul_ne_zero hs0 (pow_ne_zero 2 hs0)
  · have e : (p+q)+(s • p + s^2 • q) = (1+s) • p + (1+s^2) • q := by
      rw [add_smul,add_smul,one_smul,one_smul]
      abel
    rw [e,ha]
    exact mul_ne_zero hs' hs''
  · rw [zornPolar_add_left,zornPolar_add_right,zornPolar_add_right,
      zornPolar_smul_right,zornPolar_smul_right,zornPolar_smul_right,zornPolar_smul_right,
      hAlt p,hAlt q,hpq,zornPolar_symm q p,hpq,
      mul_zero,mul_zero,mul_one,mul_one,zero_add,add_zero]
    have e : s^2+s = s*(s+1) := by ring
    rw [e]
    exact mul_ne_zero hs0 (add_comm (1 : F) s ▸ hs')

end OctonionRank
