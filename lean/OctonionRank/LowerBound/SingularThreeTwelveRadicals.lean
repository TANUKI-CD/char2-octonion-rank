import OctonionRank.LowerBound.SingularThreeTwelveMinimality
import OctonionRank.LowerBound.ModeSymmetry

/-! Minimum totally singular three-space restrictions. When a totally singular three-space has
exactly eleven active labels, every active label has opposing factors vanishing on the radicals
of the restriction. The second-mode version follows by exchanging the two input modes. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

/-- The full contraction of the Zorn product expands over the decomposition. -/
theorem stt_zorn_contraction_expand (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x y z : Vec 8 F) :
    dot (zorn x y) z = ∑ t, dot (d.a t) x * dot (d.b t) y * dot (d.c t) z := by
  rw [← eval_zornTensor, d.eval_eq]
  have h (P : Fin r → F) : dot (fun o => ∑ t, P t * d.c t o) z = ∑ t, P t * dot (d.c t) z := by
    simp only [dot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun o _ => by ring))
  exact h (fun t => dot (d.a t) x * dot (d.b t) y)

/-- On a minimum totally singular three-space, active labels vanish on a second-input radical. -/
theorem zorn_eleven_label_second_radical [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W) (h11 : (subspaceSupport d.a W).card = 11)
    (y0 : Vec 8 F) (hy0 : ∀ x ∈ W, zorn x y0 = 0) :
    ∀ i ∈ subspaceSupport d.a W, dot (d.b i) y0 = 0 := by
  obtain ⟨A, hA, _⟩ := exists_basis_columns W hW
  intro i hi
  by_contra hb
  rw [← hA] at hi h11
  have h := restrict_rank_succ_le_of_second_radical zornTensor d A y0 (by
    intro x
    rw [eval_zornTensor]
    exact hy0 _ (hA ▸ ⟨x, rfl⟩)) i hi hb
  have hl := zorn_singular_three_restriction_lower A (fun x => hWN _ (hA ▸ ⟨x, rfl⟩)) (hA ▸ hW)
  omega

/-- On a minimum totally singular three-space, active output factors are killed by an output
radical covector. -/
theorem zorn_eleven_label_output_radical [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W) (h11 : (subspaceSupport d.a W).card = 11)
    (z0 : Vec 8 F) (hz0 : ∀ x ∈ W, ∀ y, dot z0 (zorn x y) = 0) :
    ∀ i ∈ subspaceSupport d.a W, dot z0 (d.c i) = 0 := by
  obtain ⟨A, hA, _⟩ := exists_basis_columns W hW
  intro i hi
  by_contra hc
  rw [← hA] at hi h11
  have h := restrict_rank_succ_le_of_output_radical zornTensor d A z0 (by
    intro x y
    rw [eval_zornTensor]
    exact hz0 _ (hA ▸ ⟨x, rfl⟩) y) i hi hc
  have hl := zorn_singular_three_restriction_lower A (fun x => hWN _ (hA ▸ ⟨x, rfl⟩)) (hA ▸ hW)
  omega

/-- The conjugation as a linear equivalence. -/
noncomputable def stt_zornConjugateEquiv : Vec 8 F ≃ₗ[F] Vec 8 F :=
  LinearEquiv.ofInvolutive zornConjugateLinear zornConjugate_involutive

theorem stt_zornConjugateEquiv_apply (x : Vec 8 F) : stt_zornConjugateEquiv x = zornConjugate x := rfl

theorem stt_dot_polar_conjugate_polar (a x : Vec 8 F) :
    dot (polarDualCoordinates (zornConjugate (polarDualCoordinates a))) (zornConjugate x) =
      dot a x := by
  simp [dot, zornConjugate, polarDualCoordinates, Fin.sum_univ_succ]
  ring

/-- Exchanging the two input modes: the new first factors read conjugated second inputs. -/
theorem stt_swapFirstSecond_dot_a (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (i : Fin r)
    (y : Vec 8 F) :
    dot ((d.toZornTrilinear.swapFirstSecond.toCoordinate).a i) (zornConjugate y) = dot (d.b i) y :=
  stt_dot_polar_conjugate_polar _ _

theorem stt_swapFirstSecond_dot_b (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (i : Fin r)
    (x : Vec 8 F) :
    dot ((d.toZornTrilinear.swapFirstSecond.toCoordinate).b i) (zornConjugate x) = dot (d.a i) x :=
  stt_dot_polar_conjugate_polar _ _

theorem stt_subspaceSupport_swapFirstSecond_a (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (Y : Submodule F (Vec 8 F)) :
    subspaceSupport (d.toZornTrilinear.swapFirstSecond.toCoordinate).a
      (Y.map (stt_zornConjugateEquiv (F := F)).toLinearMap) = subspaceSupport d.b Y := by
  ext i
  simp only [mem_subspaceSupport, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    exact ⟨y, hy, by rwa [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply, stt_swapFirstSecond_dot_a] at h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rwa [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply,
      stt_swapFirstSecond_dot_a]⟩

theorem stt_totallySingular_map_conjugate (Y : Submodule F (Vec 8 F)) (hY : TotallySingular Y) :
    TotallySingular (Y.map (stt_zornConjugateEquiv (F := F)).toLinearMap) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply, zornNorm_conjugate]
  exact hY y hy

/-- A totally singular three-space of second inputs has at least eleven active labels. -/
theorem stt_zorn_singular_three_second_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (Y : Submodule F (Vec 8 F))
    (hY : finrank F Y = 3) (hYN : TotallySingular Y) :
    11 ≤ (subspaceSupport d.b Y).card := by
  rw [← stt_subspaceSupport_swapFirstSecond_a]
  exact zorn_singular_three_subspace_support_lower _ _
    ((LinearEquiv.finrank_map_eq _ _).trans hY) (stt_totallySingular_map_conjugate Y hYN)

/-- On a minimum totally singular three-space of second inputs, active labels vanish on a
first-input radical. -/
theorem zorn_eleven_label_second_space_first_radical [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (Y : Submodule F (Vec 8 F))
    (hY : finrank F Y = 3) (hYN : TotallySingular Y) (h11 : (subspaceSupport d.b Y).card = 11)
    (x0 : Vec 8 F) (hx0 : ∀ y ∈ Y, zorn x0 y = 0) :
    ∀ i ∈ subspaceSupport d.b Y, dot (d.a i) x0 = 0 := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  let Y' := Y.map (stt_zornConjugateEquiv (F := F)).toLinearMap
  have hS : subspaceSupport e.a Y' = subspaceSupport d.b Y := stt_subspaceSupport_swapFirstSecond_a d Y
  intro i hi
  have h := zorn_eleven_label_second_radical e Y' ((LinearEquiv.finrank_map_eq _ _).trans hY)
    (stt_totallySingular_map_conjugate Y hYN) (hS ▸ h11) (zornConjugate x0) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply, ← zorn_conjugate_product, hx0 y hy]
      funext j
      fin_cases j <;> simp [zornConjugate]) i (hS ▸ hi)
  rwa [stt_swapFirstSecond_dot_b] at h

end OctonionRank
