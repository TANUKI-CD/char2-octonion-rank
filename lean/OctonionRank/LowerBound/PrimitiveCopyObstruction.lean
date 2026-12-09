import OctonionRank.LowerBound.AlternatingCopyOperators
import OctonionRank.LowerBound.IsotropicCopyPlanes

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def standardSpinCopyForm : Vec 4 F →ₗ[F] Vec 4 F →ₗ[F] F where
  toFun x := (dotLinear x).comp standardSpinCopyPairing
  map_add' x y := by
    ext v
    change dot (x+y) _ = dot x _ + dot y _
    simp [dot,add_mul,Finset.sum_add_distrib]
  map_smul' s x := by
    ext v
    change dot (s • x) _ = s * dot x _
    simp [dot,mul_assoc,Finset.mul_sum]

theorem standard_spin_copy_form_symm (x y : Vec 4 F) :
    standardSpinCopyForm x y = standardSpinCopyForm y x := by
  change dot x (standardSpinCopyPairing y) = dot y (standardSpinCopyPairing x)
  simp [dot,Fin.sum_univ_succ,standardSpinCopyPairing]
  ring

theorem standard_spin_copy_form_alternating [CharP F 2] (x : Vec 4 F) :
    standardSpinCopyForm x x = 0 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  change dot x (standardSpinCopyPairing x) = 0
  simp [dot,Fin.sum_univ_succ,standardSpinCopyPairing]
  linear_combination (x 0 * x 1 + x 2 * x 3) * hTwo

theorem standard_spin_copy_form_nondegenerate (x : Vec 4 F)
    (h : ∀ y, standardSpinCopyForm y x = 0) : x = 0 := by
  classical
  apply standard_spin_copy_pairing_injective
  rw [map_zero]
  funext i
  have he := h (Pi.single i 1)
  change dot (Pi.single i 1) (standardSpinCopyPairing x) = 0 at he
  simpa [dot,Pi.single_apply,ite_mul] using he

def primitiveSpinParameter (a : Vec 5 F) : Vec 8 F := ![0,a 0,a 1,a 2,a 0,a 3,a 4,0]

def primitiveSpinOperator : Vec 5 F →ₗ[F] (Vec 4 F →ₗ[F] Vec 4 F) where
  toFun a := standardSpinCopyOperator (primitiveSpinParameter a)
  map_add' a b := by
    apply LinearMap.ext
    intro v
    funext i
    fin_cases i <;> simp [standardSpinCopyOperator,primitiveSpinParameter] <;> ring
  map_smul' c a := by
    apply LinearMap.ext
    intro v
    funext i
    fin_cases i <;> simp [standardSpinCopyOperator,primitiveSpinParameter] <;> ring

theorem primitive_spin_operator_injective : Function.Injective (primitiveSpinOperator (F := F)) := by
  intro a b h
  have h' (j i : Fin 4) := congrArg (fun A : Vec 4 F →ₗ[F] Vec 4 F => A (Pi.single j 1) i) h
  funext i
  fin_cases i
  · simpa [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter] using h' 0 0
  · simpa [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter] using h' 3 0
  · simpa [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter] using h' 2 0
  · simpa [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter] using h' 2 1
  · simpa [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter] using h' 3 1

theorem primitive_spin_operator_identity :
    primitiveSpinOperator (Pi.single 0 1 : Vec 5 F) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [primitiveSpinOperator,standardSpinCopyOperator,primitiveSpinParameter]

def copyPlanePreservers (U W : Submodule F (Vec 4 F)) :
    Submodule F (Vec 4 F →ₗ[F] Vec 4 F) where
  carrier := {A | (∀ u ∈ U, A u ∈ U) ∧ ∀ w ∈ W, A w ∈ W}
  zero_mem' := ⟨fun _ _ => U.zero_mem,fun _ _ => W.zero_mem⟩
  add_mem' := fun ⟨haU,haW⟩ ⟨hbU,hbW⟩ =>
    ⟨fun u hu => U.add_mem (haU u hu) (hbU u hu),fun w hw => W.add_mem (haW w hw) (hbW w hw)⟩
  smul_mem' s := fun ⟨haU,haW⟩ =>
    ⟨fun u hu => U.smul_mem s (haU u hu),fun w hw => W.smul_mem s (haW w hw)⟩

def spinBasisScalingLinear (e : Vec 4 F ≃ₗ[F] Vec 4 F) :
    Vec 4 F →ₗ[F] (Vec 4 F →ₗ[F] Vec 4 F) where
  toFun := spinBasisScaling e
  map_add' a b := by
    apply LinearMap.ext
    intro v
    apply e.symm.injective
    funext i
    change e.symm (spinBasisScaling e (a+b) v) i =
      e.symm (spinBasisScaling e a v + spinBasisScaling e b v) i
    rw [map_add,Pi.add_apply,spin_basis_scaling_coordinate,spin_basis_scaling_coordinate,
      spin_basis_scaling_coordinate]
    exact add_mul _ _ _
  map_smul' s a := by
    apply LinearMap.ext
    intro v
    apply e.symm.injective
    funext i
    change e.symm (spinBasisScaling e (s • a) v) i = e.symm (s • spinBasisScaling e a v) i
    rw [map_smul,Pi.smul_apply,spin_basis_scaling_coordinate,spin_basis_scaling_coordinate]
    exact mul_assoc _ _ _

theorem spin_basis_scaling_identity (e : Vec 4 F ≃ₗ[F] Vec 4 F) :
    spinBasisScalingLinear e (fun _ => 1) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply e.symm.injective
  funext i
  change e.symm (spinBasisScaling e (fun _ => 1) v) i = e.symm v i
  rw [spin_basis_scaling_coordinate,one_mul]

theorem primitive_copy_operators_not_lifted_in_regular_case [CharP F 2]
    (U W : Submodule F (Vec 4 F)) (hUW : IsCompl U W)
    (hU : finrank F U = 2) (hW : finrank F W = 2)
    (p q : Vec 4 F) (hp : p ∈ U) (hq : q ∈ U) (hpq : standardSpinCopyForm p q = 1)
    (e : Vec 4 F ≃ₗ[F] Vec 4 F)
    (hLift : ∀ a : Vec 5 F, ∃ δ : Vec 4 F, ∃ D ∈ copyPlanePreservers U W,
      primitiveSpinOperator a = spinBasisScaling e δ + D) : False := by
  classical
  let Z := copyPlanePreservers U W
  let P := Z.mkQ.comp (primitiveSpinOperator (F := F))
  let A := Z.mkQ.comp (spinBasisScalingLinear e)
  let b : Vec 5 F := Pi.single 0 1
  have hb : b ≠ 0 := by
    intro h
    have he := congrFun h 0
    simp [b] at he
  have hPker : P.ker ≤ Submodule.span F {b} := by
    intro a ha
    have ha' : primitiveSpinOperator a ∈ Z :=
      (Submodule.Quotient.mk_eq_zero Z).mp ha
    have hAlt (v : Vec 4 F) : standardSpinCopyForm v (primitiveSpinOperator a v) = 0 :=
      standard_spin_copy_operator_alternating (primitiveSpinParameter a) v
    let x := primitiveSpinParameter a
    have hTau : x 1 + x 4 = 0 := by
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      change a 0 + a 0 = 0
      rw [← two_mul,hTwo,zero_mul]
    have hSquare (v : Vec 4 F) :
        primitiveSpinOperator a (primitiveSpinOperator a v) =
          (x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • v := by
      change standardSpinCopyOperator x (standardSpinCopyOperator x v) = _
      rw [standard_spin_copy_operator_square,hTau,zero_smul,zero_add]
    obtain ⟨s,hs⟩ := primitive_copy_operator_scalar_of_regular_complement
      standardSpinCopyForm standard_spin_copy_form_alternating standard_spin_copy_form_symm
      standard_spin_copy_form_nondegenerate (primitiveSpinOperator a) hAlt _ hSquare
      U W hUW hU hW ha'.1 ha'.2 p q hp hq hpq
    apply Submodule.mem_span_singleton.mpr
    refine ⟨s,primitive_spin_operator_injective ?_⟩
    rw [map_smul,primitive_spin_operator_identity,hs]
  have h1 : finrank F P.ker ≤ 1 := (Submodule.finrank_mono hPker).trans_eq (finrank_span_singleton hb)
  let ones : Vec 4 F := fun _ => 1
  have hOnes : ones ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hSpan : Submodule.span F {ones} ≤ A.ker := by
    rw [Submodule.span_le,Set.singleton_subset_iff]
    apply LinearMap.mem_ker.mpr
    change Z.mkQ (spinBasisScalingLinear e ones) = 0
    rw [spin_basis_scaling_identity]
    exact (Submodule.Quotient.mk_eq_zero Z).mpr ⟨fun _ h => h,fun _ h => h⟩
  have h2 : 1 ≤ finrank F A.ker := (finrank_span_singleton hOnes).symm.le.trans (Submodule.finrank_mono hSpan)
  have hMono : P.range ≤ A.range := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨δ,D,hD,he⟩ := hLift a
    refine ⟨δ,?_⟩
    change Z.mkQ (spinBasisScalingLinear e δ) = Z.mkQ (primitiveSpinOperator a)
    rw [he,map_add,(show Z.mkQ D = 0 from (Submodule.Quotient.mk_eq_zero Z).mpr hD),add_zero]
    rfl
  have h3 := Submodule.finrank_mono hMono
  have hP := P.finrank_range_add_finrank_ker
  have hA := A.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hP hA
  omega

theorem primitive_copy_operators_not_lifted [CharP F 2] [IsAlgClosed F]
    (U W : Submodule F (Vec 4 F)) (hUW : IsCompl U W)
    (hU : finrank F U = 2) (hW : finrank F W = 2)
    (e : Vec 4 F ≃ₗ[F] Vec 4 F)
    (hLift : ∀ x : Vec 8 F, x 1 + x 4 = 0 →
      ∃ δ : Vec 4 F, ∃ D ∈ copyPlanePreservers U W,
        standardSpinCopyOperator x = spinBasisScaling e δ + D) : False := by
  let B := standardSpinCopyForm (F := F)
  have hReg (V : Submodule F (Vec 4 F)) (h : ∃ p ∈ V, ∃ q ∈ V, B p q ≠ 0) :
      ∃ p ∈ V, ∃ q ∈ V, B p q = 1 := by
    obtain ⟨p,hp,q,hq,hpq⟩ := h
    refine ⟨p,hp,(B p q)⁻¹ • q,V.smul_mem _ hq,?_⟩
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpq]
  have hTau (a : Vec 5 F) : primitiveSpinParameter a 1 + primitiveSpinParameter a 4 = 0 := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    change a 0 + a 0 = 0
    rw [← two_mul,hTwo,zero_mul]
  by_cases hR : ∃ p ∈ U, ∃ q ∈ U, B p q ≠ 0
  · obtain ⟨p,hp,q,hq,hpq⟩ := hReg U hR
    exact primitive_copy_operators_not_lifted_in_regular_case U W hUW hU hW p q hp hq hpq e
      (fun a => hLift (primitiveSpinParameter a) (hTau a))
  by_cases hS : ∃ p ∈ W, ∃ q ∈ W, B p q ≠ 0
  · obtain ⟨p,hp,q,hq,hpq⟩ := hReg W hS
    apply primitive_copy_operators_not_lifted_in_regular_case W U hUW.symm hW hU p q hp hq hpq e
    intro a
    obtain ⟨δ,D,hD,he⟩ := hLift (primitiveSpinParameter a) (hTau a)
    exact ⟨δ,D,⟨hD.2,hD.1⟩,he⟩
  push Not at hR hS
  obtain ⟨N,M,hAltN,hAltM,hNU,hMW⟩ := alternating_off_blocks_of_isotropic_copy_planes
    B standard_spin_copy_form_symm standard_spin_copy_form_nondegenerate U W hUW hU hW hR hS
  have hNSq (v : Vec 4 F) : N (N v) = 0 := by
    have hv : v ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add N,(hNU u hu).1,zero_add,(hNU (N w) (hMW w hw).2.1).1]
  have hMSq (v : Vec 4 F) : M (M v) = 0 := by
    have hv : v ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add M,(hMW w hw).1,add_zero,(hMW (M u) (hNU u hu).2.1).1]
  have hN0 : N ≠ 0 := by
    let b := Module.finBasisOfFinrankEq F U hU
    have he := (hNU (b 0) (b 0).2).2.2
    intro h
    rw [h,LinearMap.zero_apply] at he
    exact b.linearIndependent.ne_zero 0 (Subtype.ext he.symm)
  have hM0 : M ≠ 0 := by
    let b := Module.finBasisOfFinrankEq F W hW
    have he := (hMW (b 0) (b 0).2).2.2
    intro h
    rw [h,LinearMap.zero_apply] at he
    exact b.linearIndependent.ne_zero 0 (Subtype.ext he.symm)
  have hDecompose (T : Vec 4 F →ₗ[F] Vec 4 F)
      (hAlt : ∀ v, B v (T v) = 0) (hSq : ∀ v, T (T v) = 0) (h0 : T ≠ 0) :
      ∃ δ : Vec 4 F, ∃ D ∈ copyPlanePreservers U W, D + T = spinBasisScaling e δ := by
    obtain ⟨x,hx⟩ := standard_spin_copy_operator_of_alternating T hAlt
    have hTau' : x 1 + x 4 = 0 := by
      apply standard_spin_copy_operator_is_primitive_of_square_zero x
      · rwa [← hx]
      · intro s hs
        have hT : T = s • LinearMap.id := hx.trans hs
        have hv := hSq (Pi.single 0 1)
        rw [hT] at hv
        change s • (s • (Pi.single 0 1 : Vec 4 F)) = 0 at hv
        have he := congrFun hv 0
        simp at he
        exact h0 (by rw [hT,he,zero_smul])
    obtain ⟨δ,D,hD,he⟩ := hLift x hTau'
    refine ⟨δ,-D,(copyPlanePreservers U W).neg_mem hD,?_⟩
    rw [hx,he]
    abel
  obtain ⟨δ,D,hD,hδ⟩ := hDecompose N hAltN hNSq hN0
  obtain ⟨γ,E,hE,hγ⟩ := hDecompose M hAltM hMSq hM0
  exact diagonal_lifts_of_opposite_off_blocks_impossible U W hUW hU e δ γ D E N M
    hD.1 hD.2 hE.1 (fun u hu => (hNU u hu).1) (fun u hu => (hNU u hu).2.1)
    (fun u hu => (hNU u hu).2.2) hδ hγ

end OctonionRank
