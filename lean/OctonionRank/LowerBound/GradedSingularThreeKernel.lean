import OctonionRank.LowerBound.HomogeneousExteriorKernel
import OctonionRank.LowerBound.SingularThree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Prod

namespace OctonionRank

open Module MvPolynomial

noncomputable section

variable {F : Type*} [Field F]

def singularThreeSymbolicInput (F : Type*) [Field F] : Vec 8 (MvPolynomial (Fin 3) F) :=
  ![X 0,X 1,X 2,0,0,0,0,0]

def homogeneousCoefficientVector (n : ℕ) :
    (Fin 8 → homogeneousSubmodule (Fin 3) F n) →ₗ[F] Vec 8 (MvPolynomial (Fin 3) F) :=
  LinearMap.pi (fun i => (homogeneousSubmodule (Fin 3) F n).subtype.comp (LinearMap.proj i))

def singularThreeGradedKernel (n : ℕ) (free : Bool) :
    Submodule F (Fin 8 → homogeneousSubmodule (Fin 3) F (n+1)) :=
  ((zornLeft (singularThreeSymbolicInput F)).restrictScalars F ∘ₗ
    homogeneousCoefficientVector (F := F) (n+1)).ker ⊓
    if free then ⊤ else (LinearMap.proj (6 : Fin 8)).ker

def singularThreeFreeCoordinate (n : ℕ) (free : Bool) : Submodule F (homogeneousSubmodule (Fin 3) F (n+1)) :=
  if free then ⊤ else ⊥

set_option maxHeartbeats 1000000 in
noncomputable def singularThreeGradedKernelEquiv (n : ℕ) (free : Bool) :
    singularThreeGradedKernel (F := F) n free ≃ₗ[F]
      (homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1)).ker ×
      (homogeneousExteriorBlock (F := F) n).ker × singularThreeFreeCoordinate (F := F) n free := by
  let H := homogeneousSubmodule (Fin 3) F (n+1)
  let S := (homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1)).ker
  let E := (homogeneousExteriorBlock (F := F) n).ker
  let R := singularThreeFreeCoordinate (F := F) n free
  let K := singularThreeGradedKernel (F := F) n free
  have hMain (p : Fin 8 → H) :
      p ∈ K ↔ ![p 0,p 4,p 5] ∈ S ∧ ![-p 7,p 1,p 2] ∈ E ∧ p 3 = 0 ∧ p 6 ∈ R := by
    change (zorn (singularThreeSymbolicInput F) (fun i => (p i).1) = 0 ∧
      p ∈ (if free then (⊤ : Submodule F (Fin 8 → H)) else (LinearMap.proj (6 : Fin 8)).ker)) ↔ _
    have hSide : p ∈ (if free then (⊤ : Submodule F (Fin 8 → H)) else (LinearMap.proj (6 : Fin 8)).ker) ↔
        p 6 ∈ R := by
      cases free <;> simp [R,singularThreeFreeCoordinate]
    rw [hSide]
    have hSc : (![p 0,p 4,p 5] : Fin 3 → H) ∈ S ↔
        X (0 : Fin 3) * (p 0).1 + X (1 : Fin 3) * (p 4).1 + X (2 : Fin 3) * (p 5).1 = 0 := by
      change homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1) ![p 0,p 4,p 5] = 0 ↔ _
      rw [← Subtype.coe_inj]
      simp [homogeneousScalarBlock,Fin.sum_univ_three,add_assoc]
    have hEx : (![-p 7,p 1,p 2] : Fin 3 → H) ∈ E ↔
        X (0 : Fin 3) * (p 1).1 + X (1 : Fin 3) * (p 7).1 = 0 ∧
        X (0 : Fin 3) * (p 2).1 + X (2 : Fin 3) * (p 7).1 = 0 ∧
        X (1 : Fin 3) * (p 2).1 - X (2 : Fin 3) * (p 1).1 = 0 := by
      constructor
      · intro he
        change homogeneousExteriorBlock (F := F) n ![-p 7,p 1,p 2] = 0 at he
        refine ⟨?_,?_,?_⟩
        · have h := congrArg Subtype.val (congrFun he 0)
          simpa [homogeneousExteriorBlock,homogeneousMulX] using h
        · have h := congrArg Subtype.val (congrFun he 1)
          simpa [homogeneousExteriorBlock,homogeneousMulX] using h
        · exact congrArg Subtype.val (congrFun he 2)
      · rintro ⟨h0,h1,h2⟩
        apply LinearMap.mem_ker.mpr
        funext i
        apply Subtype.ext
        fin_cases i <;> simp [homogeneousExteriorBlock,homogeneousMulX,h0,h1,h2]
    rw [hSc,hEx]
    constructor
    · rintro ⟨h,hR⟩
      have h3 : X (0 : Fin 3) * (p 3).1 = 0 := by
        simpa [zorn,singularThreeSymbolicInput] using congrFun h (3 : Fin 8)
      refine ⟨?_,⟨?_,?_,?_⟩,Subtype.ext ((mul_eq_zero.mp h3).resolve_left (X_ne_zero _)),hR⟩
      · simpa [zorn,singularThreeSymbolicInput] using congrFun h (0 : Fin 8)
      · simpa [zorn,singularThreeSymbolicInput,mul_comm (p 7).1 (X (1 : Fin 3))] using congrFun h (1 : Fin 8)
      · simpa [zorn,singularThreeSymbolicInput,mul_comm (p 7).1 (X (2 : Fin 3))] using congrFun h (2 : Fin 8)
      · simpa [zorn,singularThreeSymbolicInput] using congrFun h (6 : Fin 8)
    · rintro ⟨h0,⟨h1,h2,h6⟩,h3,hR⟩
      refine ⟨?_,hR⟩
      funext i
      fin_cases i <;>
        simp [zorn,singularThreeSymbolicInput,h3,h0,h1,h2,h6,
          mul_comm (p 7).1 (X (1 : Fin 3)),mul_comm (p 7).1 (X (2 : Fin 3))]
  let f : K →ₗ[F] S × E × R := {
    toFun p := ⟨⟨![p.1 0,p.1 4,p.1 5],((hMain p.1).mp p.2).1⟩,
      ⟨![-p.1 7,p.1 1,p.1 2],((hMain p.1).mp p.2).2.1⟩,
      ⟨p.1 6,((hMain p.1).mp p.2).2.2.2⟩⟩
    map_add' p q := by
      apply Prod.ext
      · apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      · apply Prod.ext
        · apply Subtype.ext
          funext i
          fin_cases i
          · change -(p.1 7 + q.1 7) = -p.1 7 + -q.1 7
            exact neg_add _ _
          · rfl
          · rfl
        · rfl
    map_smul' a p := by
      apply Prod.ext
      · apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      · apply Prod.ext
        · apply Subtype.ext
          funext i
          fin_cases i
          · change -(a • p.1 7) = a • -p.1 7
            exact (smul_neg _ _).symm
          · rfl
          · rfl
        · rfl }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro p q h
    apply Subtype.ext
    have hs := congrArg (fun x : S × E × R => x.1.1) h
    have he := congrArg (fun x : S × E × R => x.2.1.1) h
    have hr := congrArg (fun x : S × E × R => x.2.2.1) h
    funext i
    fin_cases i
    · exact congrFun hs 0
    · exact congrFun he 1
    · exact congrFun he 2
    · exact ((hMain p.1).mp p.2).2.2.1.trans (((hMain q.1).mp q.2).2.2.1.symm)
    · exact congrFun hs 1
    · exact congrFun hs 2
    · exact hr
    · exact neg_injective (congrFun he 0)
  · rintro ⟨s,t,r⟩
    let p : Fin 8 → H := ![s.1 0,t.1 1,t.1 2,0,s.1 1,s.1 2,r.1,-t.1 0]
    have hs : (![p 0,p 4,p 5] : Fin 3 → H) = s.1 := by
      funext i
      fin_cases i <;> rfl
    have ht : (![-p 7,p 1,p 2] : Fin 3 → H) = t.1 := by
      funext i
      fin_cases i <;> simp [p]
    have hp : p ∈ K := (hMain p).mpr ⟨hs.symm ▸ s.2,ht.symm ▸ t.2,rfl,r.2⟩
    exact ⟨⟨p,hp⟩,Prod.ext (Subtype.ext hs) (Prod.ext (Subtype.ext ht) rfl)⟩

theorem singular_three_graded_kernel_dimension (n : ℕ) (free : Bool) :
    finrank F (singularThreeGradedKernel (F := F) n free) + (n+4).choose 2 =
      (if free then 4 else 3) * (n+3).choose 2 + (n+2).choose 2 := by
  let S := (homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1)).ker
  let E := (homogeneousExteriorBlock (F := F) n).ker
  let R := singularThreeFreeCoordinate (F := F) n free
  have : Module.Finite F (homogeneousSubmodule (Fin 3) F (n+1)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  have : Module.Finite F (homogeneousSubmodule (Fin 3) F n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F n)
  have : Module.Finite F S := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite F E := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite F R := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite F (E × R) := _root_.Module.Finite.prod
  have : Module.Free F S := Module.Free.of_divisionRing F S
  have : Module.Free F E := Module.Free.of_divisionRing F E
  have : Module.Free F R := Module.Free.of_divisionRing F R
  have hOuter : finrank F (S × E × R) = finrank F S + finrank F (E × R) :=
    Module.finrank_prod
  have hInner : finrank F (E × R) = finrank F E + finrank F R :=
    Module.finrank_prod
  have hScalar := ternary_scalar_block_kernel_dimension (F := F) (n+1)
  rw [show n+1+3 = n+4 by omega,show n+1+2 = n+3 by omega] at hScalar
  have hExt := homogeneous_exterior_kernel_dimension (F := F) n
  rw [(singularThreeGradedKernelEquiv (F := F) n free).finrank_eq]
  change finrank F (S × E × R) + (n+4).choose 2 = _
  rw [hOuter,hInner]
  change finrank F S + ((finrank F (homogeneousExteriorBlock (F := F) n).ker) + finrank F R) +
    (n+4).choose 2 = _
  rw [hExt]
  dsimp [R,S]
  cases free
  · have hR : finrank F (singularThreeFreeCoordinate (F := F) n false) = 0 :=
      finrank_bot F _
    rw [hR]
    simp only [Bool.false_eq_true,ite_false,add_zero]
    omega
  · have hR : finrank F (singularThreeFreeCoordinate (F := F) n true) = (n+3).choose 2 := by
      change finrank F (⊤ : Submodule F (homogeneousSubmodule (Fin 3) F (n+1))) = _
      rw [finrank_top,ternary_homogeneous_polynomial_dimension,show n+1+2 = n+3 by omega]
    rw [hR]
    simp only [ite_true]
    omega

end
end OctonionRank
