import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OctonionRank

open Module

variable {F X V Z : Type*} [Field F]
variable [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V]
variable [AddCommGroup Z] [Module F Z]

/-- The basis-free Gale comparison sends a left relation of the output
columns through the inverse weight map and modulo the input image. -/
def galeComparison (B : X →ₗ[F] V) (C : V →ₗ[F] Z) (D : V ≃ₗ[F] V) :
    C.ker →ₗ[F] V ⧸ B.range :=
  B.range.mkQ.comp (D.symm.toLinearMap.comp C.ker.subtype)

/-- At nonzero weights, the Gale kernel is precisely the right kernel of
the contracted slice, with the explicit map given by multiplication by the
weights after the input-factor map. -/
noncomputable def galeKernelEquiv (B : X →ₗ[F] V) (C : V →ₗ[F] Z)
    (D : V ≃ₗ[F] V) (hB : Function.Injective B) :
    (C.comp (D.toLinearMap.comp B)).ker ≃ₗ[F] (galeComparison B C D).ker := by
  let L := (C.comp (D.toLinearMap.comp B)).ker
  let G := galeComparison B C D
  let g : L →ₗ[F] G.ker := {
    toFun := fun x => ⟨⟨D (B x.1), x.2⟩, by
      change B.range.mkQ (D.symm (D (B x.1))) = 0
      rw [D.symm_apply_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x.1, rfl⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      change D (B (x.1 + y.1)) = D (B x.1) + D (B y.1)
      rw [map_add, map_add]
    map_smul' := by
      intro a x
      apply Subtype.ext
      apply Subtype.ext
      change D (B (a • x.1)) = a • D (B x.1)
      rw [map_smul, map_smul]
  }
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply hB
    apply D.injective
    exact congrArg (fun v : G.ker => v.1.1) h
  · intro y
    have hy : B.range.mkQ (D.symm y.1.1) = 0 := y.2
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨x, hx⟩ := hy
    have he : D (B x) = y.1.1 := by rw [hx, D.apply_symm_apply]
    have hxL : x ∈ L := by
      change C (D (B x)) = 0
      rw [he]
      exact y.1.2
    refine ⟨⟨x,hxL⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)

theorem gale_comparison_rank_add_slice_kernel [Module.Finite F V]
    (B : X →ₗ[F] V) (C : V →ₗ[F] Z) (D : V ≃ₗ[F] V) (hB : Function.Injective B) :
    finrank F (galeComparison B C D).range +
      finrank F (C.comp (D.toLinearMap.comp B)).ker = finrank F C.ker := by
  rw [(galeKernelEquiv B C D hB).finrank_eq]
  exact (galeComparison B C D).finrank_range_add_finrank_ker

theorem gale_comparison_zero_of_equal_slice_kernel [Module.Finite F V]
    (B : X →ₗ[F] V) (C : V →ₗ[F] Z) (D : V ≃ₗ[F] V) (hB : Function.Injective B)
    (hDim : finrank F (C.comp (D.toLinearMap.comp B)).ker = finrank F C.ker) :
    galeComparison B C D = 0 := by
  have h := gale_comparison_rank_add_slice_kernel B C D hB
  have hZero : finrank F (galeComparison B C D).range = 0 := by omega
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hZero)

/-- Restricting to zero in a set of coordinates loses its size minus the
dimension of the projection of the relation space to those coordinates.
The projection is represented here by an arbitrary linear surjection. -/
theorem rank_after_coordinate_cut [Module.Finite F V] [Module.Finite F X]
    (C : V →ₗ[F] Z) (P : V →ₗ[F] X) (hP : Function.Surjective P) :
    finrank F (C.domRestrict P.ker).range + finrank F X =
      finrank F C.range + finrank F (P.domRestrict C.ker).range := by
  let A := (C.domRestrict P.ker).ker
  let B := (P.domRestrict C.ker).ker
  have hAB : finrank F A = finrank F B := by
    let f : A →ₗ[F] B := {
      toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hF : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : B => z.1.1) h))
      · intro y
        exact ⟨⟨⟨y.1.1, y.2⟩, y.1.2⟩, rfl⟩
    exact (LinearEquiv.ofBijective f hF).finrank_eq
  have h₀ := C.finrank_range_add_finrank_ker
  have h₁ := P.finrank_range_add_finrank_ker
  have h₂ := (C.domRestrict P.ker).finrank_range_add_finrank_ker
  have h₃ := (P.domRestrict C.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hP, finrank_top] at h₁
  change _ + finrank F A = _ at h₂
  change _ + finrank F B = _ at h₃
  omega

/-- A first-order calculation at a simple diagonal zero. The (D_0)
kernel is the erased-coordinate space and (D_1) acts invertibly there.
The derivative of the slice must send its kernel into its image. -/
theorem gale_simple_root_image_eq
    {I : Type*} [AddCommGroup I] [Module F I]
    [Module.Finite F V] [Module.Finite F X]
    (B : X →ₗ[F] V) (C : V →ₗ[F] Z) (D₀ D₁ : V →ₗ[F] V)
    (J : I →ₗ[F] V) (P : V →ₗ[F] I) (Δ : I ≃ₗ[F] I)
    (hB : Function.Injective B) (hPJ : ∀ u, P (J u) = u)
    (hKernel : D₀.ker = J.range) (hPD : ∀ y, P (D₀ y) = 0)
    (hD₁ : ∀ u, D₁ (J u) = J (Δ u))
    (hDerivative : ∀ x, C (D₀ (B x)) = 0 →
      C (D₁ (B x)) ∈ (C.comp (D₀.comp B)).range)
    (hR : finrank F (C.comp (D₀.comp B)).ker = finrank F C.ker) :
    (B.range.comap J).map Δ.toLinearMap = C.ker.map P := by
  let S := C.comp (D₀.comp B)
  let U := B.range.comap J
  let F₁ := P.domRestrict C.ker
  have hI : U.map Δ.toLinearMap ≤ C.ker.map P := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨x,hx⟩ : J u ∈ B.range := hu
    have hx₀ : D₀ (B x) = 0 := by
      rw [hx]
      have hm : J u ∈ D₀.ker := by rw [hKernel]; exact ⟨u,rfl⟩
      exact hm
    obtain ⟨w,hw⟩ := hDerivative x (by rw [hx₀,map_zero])
    have hw' : C (D₀ (B w)) = C (J (Δ u)) := by
      change C (D₀ (B w)) = C (D₁ (B x)) at hw
      rwa [hx,hD₁] at hw
    refine ⟨J (Δ u) - D₀ (B w), ?_, ?_⟩
    · change C (J (Δ u) - D₀ (B w)) = 0
      rw [map_sub, hw', sub_self]
    · change P (J (Δ u) - D₀ (B w)) = Δ u
      rw [map_sub,hPJ,hPD,sub_zero]
  let f : S.ker →ₗ[F] F₁.ker := {
    toFun := fun x => ⟨⟨D₀ (B x.1), x.2⟩, hPD (B x.1)⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      change D₀ (B (x.1 + y.1)) = D₀ (B x.1) + D₀ (B y.1)
      rw [map_add,map_add]
    map_smul' := by
      intro c x
      apply Subtype.ext
      apply Subtype.ext
      change D₀ (B (c • x.1)) = c • D₀ (B x.1)
      rw [map_smul,map_smul]
  }
  have hZero (x : f.ker) : D₀ (B x.1.1) = 0 :=
    congrArg (fun y : F₁.ker => y.1.1) x.2
  have hReconstruct (x : f.ker) : J (P (B x.1.1)) = B x.1.1 := by
    have hx : B x.1.1 ∈ D₀.ker := hZero x
    rw [hKernel] at hx
    obtain ⟨u,hu⟩ := hx
    rw [← hu,hPJ]
  let g : f.ker →ₗ[F] U := {
    toFun := fun x => ⟨P (B x.1.1), by
      change J (P (B x.1.1)) ∈ B.range
      rw [hReconstruct]
      exact ⟨x.1.1,rfl⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change P (B (x.1.1 + y.1.1)) = P (B x.1.1) + P (B y.1.1)
      rw [map_add,map_add]
    map_smul' := by
      intro c x
      apply Subtype.ext
      change P (B (c • x.1.1)) = c • P (B x.1.1)
      rw [map_smul,map_smul]
  }
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have he := congrArg (fun u : U => J u.1) h
      change J (P (B x.1.1)) = J (P (B y.1.1)) at he
      rw [hReconstruct,hReconstruct] at he
      exact Subtype.ext (Subtype.ext (hB he))
    · intro u
      obtain ⟨x,hx⟩ : J u.1 ∈ B.range := u.2
      have hx₀ : D₀ (B x) = 0 := by
        rw [hx]
        have hm : J u.1 ∈ D₀.ker := by rw [hKernel]; exact ⟨u.1,rfl⟩
        exact hm
      have hxS : x ∈ S.ker := by change C (D₀ (B x)) = 0; rw [hx₀,map_zero]
      have hxf : (⟨x,hxS⟩ : S.ker) ∈ f.ker := by
        change f ⟨x,hxS⟩ = 0
        exact Subtype.ext (Subtype.ext hx₀)
      refine ⟨⟨⟨x,hxS⟩,hxf⟩,Subtype.ext ?_⟩
      change P (B x) = u.1
      rw [hx,hPJ]
  have hDim := (LinearEquiv.ofBijective g hg).finrank_eq
  have hf := f.finrank_range_add_finrank_ker
  have hfR := Submodule.finrank_le f.range
  have hF := F₁.finrank_range_add_finrank_ker
  have hFR : F₁.range = C.ker.map P := by
    ext u
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2,hx⟩, fun ⟨x,hx,hu⟩ => ⟨⟨x,hx⟩,hu⟩⟩
  have hMap := (Submodule.equivMapOfInjective Δ.toLinearMap Δ.injective U).finrank_eq
  change finrank F S.ker = finrank F C.ker at hR
  rw [hFR] at hF
  apply Submodule.eq_of_le_of_finrank_le hI
  change finrank F (C.ker.map P) ≤ finrank F (U.map Δ.toLinearMap)
  omega

/-- A relation functional restricted to the erased coordinates annihilates
exactly the restrictions of input-evaluation vectors supported there. -/
theorem gale_restricted_annihilator_coannihilator
    {I : Type*} [AddCommGroup I] [Module F I] [Module.Finite F V] [Module.Finite F I]
    (M : Submodule F V) (J : I →ₗ[F] V) :
    ((M.dualAnnihilator).map J.dualMap).dualCoannihilator = M.comap J := by
  ext u
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h
    change J u ∈ M
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := M), Submodule.mem_dualCoannihilator]
    intro φ hφ
    exact h (J.dualMap φ) ⟨φ,hφ,rfl⟩
  · rintro h _ ⟨φ,hφ,rfl⟩
    change φ ∈ M.dualAnnihilator at hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    exact hφ (J u) h

theorem gale_restricted_annihilator_dimension
    {I : Type*} [AddCommGroup I] [Module F I] [Module.Finite F V] [Module.Finite F I]
    (M : Submodule F V) (J : I →ₗ[F] V) :
    finrank F ((M.dualAnnihilator).map J.dualMap) + finrank F (M.comap J) = finrank F I := by
  rw [← gale_restricted_annihilator_coannihilator M J]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

end OctonionRank
