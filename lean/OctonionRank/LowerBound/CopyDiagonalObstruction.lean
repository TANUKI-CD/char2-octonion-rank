import OctonionRank.LowerBound.SpinBridge
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Projection

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem spin_basis_scaling_coordinate (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ v : Vec 4 F) (i : Fin 4) :
    e.symm (spinBasisScaling e δ v) i = δ i * e.symm v i := by
  have h := spinBasisScaling_apply e δ (e.symm v)
  rw [e.apply_symm_apply] at h
  rw [h,e.symm_apply_apply]

theorem spin_basis_scalings_commute_at (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ γ v : Vec 4 F) :
    spinBasisScaling e δ (spinBasisScaling e γ v) = spinBasisScaling e γ (spinBasisScaling e δ v) := by
  apply e.symm.injective
  funext i
  rw [spin_basis_scaling_coordinate,spin_basis_scaling_coordinate,
    spin_basis_scaling_coordinate,spin_basis_scaling_coordinate]
  ring

theorem diagonal_lifts_of_opposite_off_blocks_impossible [IsAlgClosed F]
    (U V : Submodule F (Vec 4 F)) (hUV : IsCompl U V) (hU : finrank F U = 2)
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ γ : Vec 4 F)
    (D E N M : Vec 4 F →ₗ[F] Vec 4 F)
    (hD : ∀ u ∈ U, D u ∈ U) (hDV : ∀ v ∈ V, D v ∈ V) (hE : ∀ u ∈ U, E u ∈ U)
    (hN : ∀ u ∈ U, N u = 0) (hM : ∀ u ∈ U, M u ∈ V)
    (hNM : ∀ u ∈ U, N (M u) = u)
    (hδ : D + N = spinBasisScaling e δ) (hγ : E + M = spinBasisScaling e γ) : False := by
  let A := D + N
  let C := E + M
  let P := U.projection V hUV
  have hA (u : Vec 4 F) (hu : u ∈ U) : A u = D u := by
    change D u + N u = D u
    rw [hN u hu,add_zero]
  have hPres {u : Vec 4 F} (hu : u ∈ U) : A u ∈ U := by
    rw [hA u hu]
    exact hD u hu
  have hP (u : Vec 4 F) (hu : u ∈ U) : P (C u) = E u := by
    change P (E u + M u) = E u
    rw [map_add,U.projection_apply_of_mem_left hUV (hE u hu),
      U.projection_apply_of_mem_right hUV (hM u hu),add_zero]
  let A₁ : U →ₗ[F] U := A.restrict (fun u hu => hPres hu)
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank F U)
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue A₁
  obtain ⟨w,hw⟩ := hμ.exists_hasEigenvector
  have huw : A w.1 = μ • w.1 :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw.1)
  have hw0 : w.1 ≠ 0 := fun he => hw.2 (Subtype.ext he)
  have hew : e.symm w.1 ≠ 0 := by
    intro h
    apply hw0
    exact e.symm.injective (h.trans (map_zero e.symm).symm)
  obtain ⟨i,hi⟩ : ∃ i, e.symm w.1 i ≠ 0 := by
    by_contra! hn
    exact hew (funext hn)
  have hCoord (v : Vec 4 F) : e.symm (A v) i = δ i * e.symm v i := by
    change e.symm ((D + N) v) i = _
    rw [hδ,spin_basis_scaling_coordinate]
  have hEq : δ i = μ := by
    apply mul_right_cancel₀ hi
    rw [← hCoord,huw,map_smul]
    rfl
  have hComm : A (C w.1) = C (A w.1) := by
    change (D + N) ((E + M) w.1) = (E + M) ((D + N) w.1)
    rw [hδ,hγ,spin_basis_scalings_commute_at]
  have hComp : A (C w.1) = A (E w.1) + D (M w.1) + w.1 := by
    change (D + N) (E w.1 + M w.1) = _
    rw [map_add,hA _ (hE _ w.2)]
    change D (E w.1) + (D (M w.1) + N (M w.1)) = _
    rw [hNM _ w.2,add_assoc]
  have hBlock := congrArg P hComm
  rw [hComp,map_add,map_add,U.projection_apply_of_mem_left hUV (hPres (hE _ w.2)),
    U.projection_apply_of_mem_right hUV (hDV _ (hM _ w.2)),add_zero,
    U.projection_apply_of_mem_left hUV w.2,huw,map_smul,map_smul,hP _ w.2] at hBlock
  have hDiag := congrArg (fun v => e.symm v i) hBlock
  change e.symm (A (E w.1) + w.1) i = e.symm (μ • E w.1) i at hDiag
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hCoord,hEq] at hDiag
  exact hi (add_left_cancel (hDiag.trans (add_zero _).symm))

end OctonionRank
