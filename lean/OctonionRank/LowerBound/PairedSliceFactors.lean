import OctonionRank.LowerBound.NullSliceKernelPairing
import OctonionRank.LowerBound.ModeSymmetry
import OctonionRank.LowerBound.PairedPencilContraction

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_trilinear_reverse_inputs (x y z : Vec 8 F) :
    zornPolar (zorn x y) z = zornPolar (zorn (zornConjugate y) (zornConjugate x)) (zornConjugate z) := by
  rw [← zorn_conjugate_product,zornPolar_conjugate]

theorem zorn_trilinear_cycle_output (x y z : Vec 8 F) :
    zornPolar (zorn x y) z = zornPolar (zorn (zornConjugate z) x) (zornConjugate y) := by
  rw [zorn_polar_adjoint,zornPolar_symm y,zorn_trilinear_reverse_inputs]
  simp only [zornConjugate_involutive]

theorem zorn_null_first_orthogonal_contraction
    (p w y z : Vec 8 F) (hp : p ≠ 0) (hp0 : zornNorm p = 0) (hpw : zornPolar p w = 1)
    (hy : ∀ t, zornPolar (zorn p y) t = 0) (hz : ∀ t, zornPolar (zorn p t) z = 0) :
    ∀ x, zornPolar (zorn x y) z = zornPolar p x * zornPolar (zorn w y) z := by
  have hy0 : y ∈ (zornLeft p).ker := zornPolarForm_nondegenerate.1 _ hy
  have hZ (t : Vec 8 F) : dot (polarDualCoordinates z) (zorn p t) = 0 := by
    rw [← zornPolar_eq_dot_polarDual,zornPolar_symm]
    exact hz t
  obtain ⟨t,_,ht⟩ := zorn_null_kernel_contraction_factor p y (polarDualCoordinates z) hp hp0 hy0 hZ
  have hw := ht w
  rw [hpw,one_mul,← zornPolar_eq_dot_polarDual,zornPolar_symm z] at hw
  intro x
  have hx := ht x
  rw [← zornPolar_eq_dot_polarDual,zornPolar_symm z,← hw] at hx
  exact hx

theorem zorn_null_second_orthogonal_contraction
    (p w x z : Vec 8 F) (hp : p ≠ 0) (hp0 : zornNorm p = 0) (hpw : zornPolar p w = 1)
    (hx : ∀ t, zornPolar (zorn x p) t = 0) (hz : ∀ t, zornPolar (zorn t p) z = 0) :
    ∀ y, zornPolar (zorn x y) z = zornPolar p y * zornPolar (zorn x w) z := by
  intro y
  have h := zorn_null_first_orthogonal_contraction (zornConjugate p) (zornConjugate w)
    (zornConjugate x) (zornConjugate z) (zornConjugate_ne_zero hp)
    ((zornNorm_conjugate p).trans hp0) ((zornPolar_conjugate p w).trans hpw)
    (fun t => by rw [← zornConjugate_involutive t,← zorn_trilinear_reverse_inputs]; exact hx _)
    (fun t => by rw [← zornConjugate_involutive t,← zorn_trilinear_reverse_inputs]; exact hz _)
    (zornConjugate y)
  rwa [← zorn_trilinear_reverse_inputs,← zorn_trilinear_reverse_inputs,zornPolar_conjugate] at h

theorem zorn_null_third_orthogonal_contraction
    (p w x y : Vec 8 F) (hp : p ≠ 0) (hp0 : zornNorm p = 0) (hpw : zornPolar p w = 1)
    (hx : ∀ t, zornPolar (zorn x t) p = 0) (hy : ∀ t, zornPolar (zorn t y) p = 0) :
    ∀ z, zornPolar (zorn x y) z = zornPolar p z * zornPolar (zorn x y) w := by
  intro z
  have h := zorn_null_first_orthogonal_contraction (zornConjugate p) (zornConjugate w)
    x (zornConjugate y) (zornConjugate_ne_zero hp)
    ((zornNorm_conjugate p).trans hp0) ((zornPolar_conjugate p w).trans hpw)
    (fun t => by rw [← zornConjugate_involutive t,← zorn_trilinear_cycle_output]; exact hx _)
    (fun t => by rw [← zorn_trilinear_cycle_output]; exact hy _)
    (zornConjugate z)
  rwa [← zorn_trilinear_cycle_output,← zorn_trilinear_cycle_output,zornPolar_conjugate] at h

theorem zorn_null_third_pencil_detects_second_input_outside
    [Infinite F] (Y Z : Submodule F (Vec 8 F)) (hY : finrank F Y = 2)
    (hZ : finrank F Z = 2) (hZ0 : TotallySingular Z) (y' : Vec 8 F) (hy' : y' ∉ Y)
    (hy'Z : ∀ x, ∀ z ∈ Z, zornPolar (zorn x y') z = 0) :
    ∃ x, ∃ y ∈ Y, ∃ z ∈ Z, zornPolar (zorn x y) z ≠ 0 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpN,hSep⟩ := zorn_plane_has_independent_vectors Z hZ
  let K := zornCommonRightKernel p q
  let e := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  have hK : finrank F K = 2 := (zorn_null_pencil_geometry hpN hSep (hZ0 p hp)
    (hZ0 q hq) (zorn_plane_members_polar_zero hZ0 hp hq)).1
  have hToK (y : Vec 8 F) (he : ∀ x, ∀ z ∈ Z, zornPolar (zorn x y) z = 0) : e y ∈ K := by
    constructor
    · change zorn p (zornConjugate y) = 0
      apply zornPolarForm_nondegenerate.2
      intro x
      change zornPolar x (zorn p (zornConjugate y)) = 0
      rw [← zorn_polar_right_adjoint]
      exact he x p hp
    · change zorn q (zornConjugate y) = 0
      apply zornPolarForm_nondegenerate.2
      intro x
      change zornPolar x (zorn q (zornConjugate y)) = 0
      rw [← zorn_polar_right_adjoint]
      exact he x q hq
  have hEq : Y.map e.toLinearMap = K := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,hy,rfl⟩
      exact hToK y (fun x z hz => h x y hy z hz)
    · rw [e.finrank_map_eq,hY,hK]
  have hy := hToK y' hy'Z
  rw [← hEq] at hy
  obtain ⟨u,hu,he⟩ := hy
  exact hy' (e.injective he ▸ hu)

end OctonionRank
