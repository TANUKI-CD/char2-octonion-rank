import OctonionRank.LowerBound.GradedSingularThreeKernel

namespace OctonionRank

open Module MvPolynomial

noncomputable section

variable {F : Type*} [Field F]

/-- The graded kernel of the transposed left multiplication on `⟨e₀,e₁,e₂⟩`, in degree `n+1`:
output covectors `z` with `dot (zorn x y) z = 0` identically in `x`. -/
def transposeGradedKernel (n : ℕ) : Submodule F (Fin 8 → homogeneousSubmodule (Fin 3) F (n+1)) where
  carrier := {p | (p 0).1 = 0 ∧ X 0 * (p 1).1 - X 2 * (p 6).1 = 0 ∧ X 0 * (p 2).1 + X 1 * (p 6).1 = 0 ∧
    X 1 * (p 1).1 + X 2 * (p 2).1 = 0 ∧ X 0 * (p 3).1 + X 2 * (p 4).1 - X 1 * (p 5).1 = 0}
  add_mem' {p q} hp hq := by
    obtain ⟨a0,a1,a2,a3,a4⟩ := hp
    obtain ⟨b0,b1,b2,b3,b4⟩ := hq
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Pi.add_apply,Submodule.coe_add]
    · rw [a0,b0,add_zero]
    · linear_combination a1 + b1
    · linear_combination a2 + b2
    · linear_combination a3 + b3
    · linear_combination a4 + b4
  zero_mem' := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp
  smul_mem' c p hp := by
    obtain ⟨a0,a1,a2,a3,a4⟩ := hp
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Pi.smul_apply,Submodule.coe_smul,smul_eq_C_mul]
    · rw [a0,mul_zero]
    · linear_combination C c * a1
    · linear_combination C c * a2
    · linear_combination C c * a3
    · linear_combination C c * a4

set_option maxHeartbeats 1000000 in
theorem transpose_graded_kernel_dimension (n : ℕ) :
    finrank F (transposeGradedKernel (F := F) n) + (n+4).choose 2 =
      4 * (n+3).choose 2 + (n+2).choose 2 := by
  let H := homogeneousSubmodule (Fin 3) F (n+1)
  let S := (homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1)).ker
  let E := (homogeneousExteriorBlock (F := F) n).ker
  let K := transposeGradedKernel (F := F) n
  have hFH : Module.Finite F H := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  have hFn : Module.Finite F (homogeneousSubmodule (Fin 3) F n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F n)
  have hSc (v : Fin 3 → H) : v ∈ S ↔ X 0 * (v 0).1 + X 1 * (v 1).1 + X 2 * (v 2).1 = 0 := by
    change homogeneousScalarBlock (F := F) (σ := Fin 3) (n+1) v = 0 ↔ _
    rw [← Subtype.coe_inj]
    simp [homogeneousScalarBlock,Fin.sum_univ_three,add_assoc]
  have hEx (v : Fin 3 → H) : v ∈ E ↔ X 0 * (v 1).1 - X 1 * (v 0).1 = 0 ∧
      X 0 * (v 2).1 - X 2 * (v 0).1 = 0 ∧ X 1 * (v 2).1 - X 2 * (v 1).1 = 0 := by
    constructor
    · intro he
      change homogeneousExteriorBlock (F := F) n v = 0 at he
      refine ⟨?_,?_,?_⟩
      · exact congrArg Subtype.val (congrFun he 0)
      · exact congrArg Subtype.val (congrFun he 1)
      · exact congrArg Subtype.val (congrFun he 2)
    · rintro ⟨h0,h1,h2⟩
      apply LinearMap.mem_ker.mpr
      funext i
      apply Subtype.ext
      fin_cases i <;> simpa [homogeneousExteriorBlock,homogeneousMulX] using by assumption
  have hS (p : Fin 8 → H) (hp : p ∈ K) : (![p 3,-p 5,p 4] : Fin 3 → H) ∈ S := by
    rw [hSc]
    show X 0 * (p 3).1 + X 1 * (-(p 5)).1 + X 2 * (p 4).1 = 0
    rw [Submodule.coe_neg]
    linear_combination hp.2.2.2.2
  have hE (p : Fin 8 → H) (hp : p ∈ K) : (![p 6,-p 2,p 1] : Fin 3 → H) ∈ E := by
    rw [hEx]
    show X 0 * (-(p 2)).1 - X 1 * (p 6).1 = 0 ∧ X 0 * (p 1).1 - X 2 * (p 6).1 = 0 ∧
      X 1 * (p 1).1 - X 2 * (-(p 2)).1 = 0
    rw [Submodule.coe_neg]
    refine ⟨?_,?_,?_⟩
    · linear_combination -hp.2.2.1
    · linear_combination hp.2.1
    · linear_combination hp.2.2.2.1
  let φ : K →ₗ[F] S × E × H := {
    toFun p := ⟨⟨![p.1 3,-p.1 5,p.1 4],hS p.1 p.2⟩,⟨![p.1 6,-p.1 2,p.1 1],hE p.1 p.2⟩,p.1 7⟩
    map_add' p q := by
      ext i
      · fin_cases i <;> simp [neg_add] <;> ring
      · fin_cases i <;> simp [neg_add] <;> ring
      · simp
    map_smul' c p := by
      ext i
      · fin_cases i <;> simp
      · fin_cases i <;> simp
      · simp }
  have hφ : Function.Bijective φ := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      have h1 := congrArg (fun z : S × E × H => z.1.1) hpq
      have h2 := congrArg (fun z : S × E × H => z.2.1.1) hpq
      have h3 := congrArg (fun z : S × E × H => z.2.2) hpq
      simp only [φ,LinearMap.coe_mk,AddHom.coe_mk] at h1 h2 h3
      funext i
      fin_cases i
      · apply Subtype.ext; exact p.2.1.trans q.2.1.symm
      · exact congrFun h2 2
      · exact neg_injective (congrFun h2 1)
      · exact congrFun h1 0
      · exact congrFun h1 2
      · exact neg_injective (congrFun h1 1)
      · exact congrFun h2 0
      · exact h3
    · rintro ⟨s,e,r⟩
      let p : Fin 8 → H := ![0,e.1 2,-e.1 1,s.1 0,s.1 2,-s.1 1,e.1 0,r]
      have hs := (hSc s.1).mp s.2
      have he := (hEx e.1).mp e.2
      have hp : p ∈ K := by
        refine ⟨rfl,?_,?_,?_,?_⟩ <;> simp [p]
        · linear_combination he.2.1
        · linear_combination -he.1
        · linear_combination he.2.2
        · linear_combination hs
      refine ⟨⟨p,hp⟩,?_⟩
      ext i
      · fin_cases i <;> simp [φ,p]
      · fin_cases i <;> simp [φ,p]
      · simp [φ,p]
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq]
  have : Module.Finite F S := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite F E := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Free F S := Module.Free.of_divisionRing F S
  have : Module.Free F E := Module.Free.of_divisionRing F E
  rw [Module.finrank_prod,Module.finrank_prod]
  have hScalar := ternary_scalar_block_kernel_dimension (F := F) (n+1)
  have hExt := homogeneous_exterior_kernel_dimension (F := F) n
  have hH : finrank F H = (n+3).choose 2 := by
    rw [ternary_homogeneous_polynomial_dimension]
  change finrank F S + (n+1+3).choose 2 = 3 * (n+1+2).choose 2 at hScalar
  rw [show n+1+3 = n+4 by omega,show n+1+2 = n+3 by omega] at hScalar
  change finrank F S + (finrank F E + finrank F H) + _ = _
  rw [hExt,hH]
  omega

end

end OctonionRank
