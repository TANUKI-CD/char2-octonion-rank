import OctonionRank.LowerBound.ThirteenSingularFourSupport
import OctonionRank.LowerBound.SingularTransport

/-! Transport of an ordinary decomposition of the Zorn tensor by conjugation, autotopies, and
norm reflections, keeping the labels and moving the first-mode activity pattern. Every totally
singular four-space is moved to the standard one with the same active labels. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

/-- Conjugating first inputs: a decomposition with first coefficients `x ↦ a t (x̄)`. -/
theorem exists_conjugate_decomposition (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      ∀ t x, dot (d'.a t) x = dot (d.a t) (zornConjugate x) := by
  refine ⟨(d.toZornTrilinear.swapSecondThird).toCoordinate, fun t x => ?_⟩
  change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a t)))) x = _
  rw [dot_polarDualCoordinates, polarDualCoordinates_involutive, zornPolar_move_conjugate,
    ← dot_polarDualCoordinates]

/-- Exchanging the two inputs by conjugation: first coefficients `x ↦ b t (x̄)` and conjugated
outputs. -/
theorem exists_swapped_decomposition (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      (∀ t x, dot (d'.a t) x = dot (d.b t) (zornConjugate x)) ∧
        ∀ t, d'.c t = zornConjugate (d.c t) := by
  refine ⟨(d.toZornTrilinear.swapFirstSecond).toCoordinate, fun t x => ?_, fun t => rfl⟩
  change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.b t)))) x = _
  rw [dot_polarDualCoordinates, polarDualCoordinates_involutive, zornPolar_move_conjugate,
    ← dot_polarDualCoordinates]

/-- An autotopy moves a decomposition, with first coefficients composed with its inverse. -/
theorem exists_autotopy_decomposition (g : ZornAutotopy F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      ∀ t x, dot (d'.a t) (g.first x) = dot (d.a t) x := by
  let fa (t : Fin r) : Dual F (Vec 8 F) := (dotLinear (d.a t)).comp g.first.symm.toLinearMap
  let fb (t : Fin r) : Dual F (Vec 8 F) := (dotLinear (d.b t)).comp g.second.symm.toLinearMap
  have hfa (t : Fin r) (x : Vec 8 F) : dot (fun i => fa t (Pi.single i 1)) x = fa t x :=
    (linear_apply_eq_dot (fa t) x).symm
  have hfb (t : Fin r) (y : Vec 8 F) : dot (fun j => fb t (Pi.single j 1)) y = fb t y :=
    (linear_apply_eq_dot (fb t) y).symm
  refine ⟨Decomposition.ofEval (fun t i => fa t (Pi.single i 1)) (fun t j => fb t (Pi.single j 1))
    (fun t => g.output (d.c t)) (fun x y => ?_), fun t x => ?_⟩
  · rw [eval_zornTensor]
    have hlaw := g.law (g.first.symm x) (g.second.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hlaw
    rw [hlaw, ← eval_zornTensor, d.eval_eq]
    have hsum : (fun o => ∑ t, dot (d.a t) (g.first.symm x) * dot (d.b t) (g.second.symm y) *
        d.c t o) = ∑ t, (dot (d.a t) (g.first.symm x) * dot (d.b t) (g.second.symm y)) • d.c t := by
      funext o
      simp [Finset.sum_apply]
    rw [hsum, map_sum]
    funext o
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfa, hfb]
    rfl
  · change dot (fun i => fa t (Pi.single i 1)) (g.first x) = _
    rw [hfa]
    change dot (d.a t) (g.first.symm (g.first x)) = _
    rw [LinearEquiv.symm_apply_apply]

/-- A norm reflection moves a decomposition, with first coefficients composed with it. -/
theorem exists_reflection_decomposition (a : Vec 8 F) (ha : zornNorm a ≠ 0)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      ∀ t x, dot (d'.a t) (zornReflection a x) = dot (d.a t) x := by
  obtain ⟨d₁, hd₁⟩ := exists_conjugate_decomposition d
  obtain ⟨d₂, hd₂⟩ := exists_autotopy_decomposition (zornNormalizedMoufang a ha) d₁
  refine ⟨d₂, fun t x => ?_⟩
  rw [zornReflection_first a x ha, hd₂, hd₁, zornConjugate_involutive]

theorem exists_reflectionProduct_decomposition (l : List (Vec 8 F))
    (hl : ∀ a ∈ l, zornNorm a ≠ 0) (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      ∀ t x, dot (d'.a t) (zornReflectionProduct l x) = dot (d.a t) x := by
  induction l generalizing d with
  | nil => exact ⟨d, fun t x => rfl⟩
  | cons a l ih =>
      obtain ⟨d₁, hd₁⟩ := exists_reflection_decomposition a (hl a (by simp)) d
      obtain ⟨d₂, hd₂⟩ := ih (fun b hb => hl b (by simp [hb])) d₁
      refine ⟨d₂, fun t x => ?_⟩
      change dot (d₂.a t) (zornReflectionProduct l (zornReflection a x)) = _
      rw [hd₂, hd₁]

/-- Every totally singular four-space can be moved to the standard one, keeping the set of
labels active on it. -/
theorem exists_decomposition_standard_singular_four
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (W : Submodule F (Vec 8 F))
    (hW4 : finrank F W = 4) (hWs : TotallySingular W) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      SingularFourLocal.active d' = subspaceSupport d.a W := by
  let W₀ := LinearMap.range (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVecLin
  have hReg : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  have hW₀s : ∀ x ∈ W₀, zornNorm x = 0 := by
    rintro _ ⟨x, rfl⟩
    change zornNorm ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x) = 0
    rw [canonicalSingularFour_mulVec]
    simp [zornNorm]
  have hW₀4 : finrank F W₀ = 4 := by
    have hInj : Function.Injective (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVecLin := by
      intro x y h
      change (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x =
        canonicalSingularFour.mulVec y at h
      rw [canonicalSingularFour_mulVec, canonicalSingularFour_mulVec] at h
      funext i
      fin_cases i
      all_goals first
        | exact congrFun h 0
        | exact congrFun h 1
        | exact congrFun h 2
        | exact congrFun h 3
    change finrank F (LinearMap.range _) = 4
    rw [LinearMap.finrank_range_of_inj hInj]
    simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨l, hl, hmap⟩ := zorn_reflectionProduct_maps_singular_subspaces ⊤ W W₀ hReg le_top le_top
    hWs hW₀s (by rw [hW4, hW₀4])
  obtain ⟨d', hd'⟩ := exists_reflectionProduct_decomposition l (fun a ha => (hl a ha).2) d
  refine ⟨d', ?_⟩
  ext t
  rw [SingularFourLocal.active, mem_subspaceSupport, mem_subspaceSupport]
  change (∃ x ∈ W₀, dot (d'.a t) x ≠ 0) ↔ _
  rw [← hmap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
    refine ⟨x, hx, ?_⟩
    rwa [zornReflectionProductLinear_apply, hd'] at hne
  · rintro ⟨x, hx, hne⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rwa [zornReflectionProductLinear_apply, hd']

end OctonionRank
