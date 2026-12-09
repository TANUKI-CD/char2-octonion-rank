import OctonionRank.LowerBound.SingularThreeTwelveCanonical
import OctonionRank.LowerBound.SmoothConicGale

/-! Decomposition-side Gale data of the canonical totally singular three-space `⟨e₀,e₁,e₂⟩`.
For any decomposition of the Zorn tensor, the labels active on the canonical space give restricted
first forms, a second-input evaluation map, and an output map, and left multiplication on the
canonical space factors through the weight diagonal. The statements hold for any number of labels
and any number of active labels. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

section Setup

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)

/-- The labels active on the canonical three-space. -/
noncomputable abbrev canonicalLocal : Finset (Fin r) :=
  subspaceSupport d.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F))

/-- The restricted first form of an active label on the coordinates of the canonical space. -/
noncomputable def localForm (i : canonicalLocal d) : Vec 3 F →ₗ[F] F :=
  (dotLinear (d.a i.1)).comp (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin

/-- Evaluation of a second input on the second factors of the active labels. -/
noncomputable def localSecond : Vec 8 F →ₗ[F] (canonicalLocal d → F) :=
  LinearMap.pi (fun i => dotLinear (d.b i.1))

/-- The output map sending a weight vector to the corresponding combination of output factors. -/
noncomputable def localOutput : (canonicalLocal d → F) →ₗ[F] Vec 8 F :=
  ∑ i : canonicalLocal d, (LinearMap.proj i : (canonicalLocal d → F) →ₗ[F] F).smulRight (d.c i.1)

theorem localForm_apply (i : canonicalLocal d) (v : Vec 3 F) :
    localForm d i v = dot (d.a i.1) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) :=
  rfl

theorem localSecond_apply (y : Vec 8 F) (i : canonicalLocal d) :
    localSecond d y i = dot (d.b i.1) y := rfl

theorem localOutput_apply (u : canonicalLocal d → F) :
    localOutput d u = ∑ i : canonicalLocal d, u i • d.c i.1 := by
  simp [localOutput, LinearMap.sum_apply]

/-- Every active label has a nonzero restricted first form. -/
theorem localForm_ne_zero (i : canonicalLocal d) : localForm d i ≠ 0 := by
  intro h
  obtain ⟨x, hx, hne⟩ := (mem_subspaceSupport _ _ _).mp i.2
  obtain ⟨v, rfl⟩ := hx
  exact hne (LinearMap.congr_fun h v)

/-- Left multiplication on the canonical three-space factors through the active labels. -/
theorem local_factorization (v : Vec 3 F) :
    zornLeft ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) =
      (localOutput d).comp ((termDiagonal (fun i => localForm d i v)).comp (localSecond d)) := by
  classical
  apply LinearMap.ext
  intro y
  change zorn _ y = _
  rw [← eval_zornTensor, stt_eval_sum_smul _ d]
  simp only [LinearMap.comp_apply, localOutput_apply, localForm_apply]
  change _ = ∑ i : canonicalLocal d, (dot (d.a i.1) _ * dot (d.b i.1) y) • d.c i.1
  rw [Finset.sum_coe_sort (canonicalLocal d)
    (fun t => (dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) *
      dot (d.b t) y) • d.c t)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have h0 : dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) = 0 := by
    by_contra hne
    exact ht ((mem_subspaceSupport _ _ _).mpr ⟨_, ⟨v, rfl⟩, hne⟩)
  rw [h0, zero_mul, zero_smul]

theorem localSecond_ker : LinearMap.ker (localSecond d) = labelKernel d.b (canonicalLocal d) := by
  ext y
  simp only [LinearMap.mem_ker, mem_labelKernel]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i.1 i.2

theorem finrank_range_localSecond :
    finrank F (LinearMap.range (localSecond d)) =
      finrank F (labelSpan (F := F) d.b (canonicalLocal d)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (localSecond d)
  have h2 := labelKernel_finrank d.b (canonicalLocal d)
  rw [localSecond_ker] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

theorem range_localOutput :
    LinearMap.range (localOutput d) = labelSpan (F := F) d.c (canonicalLocal d) := by
  classical
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [localOutput_apply]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩))
  · rw [labelSpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
    rw [localOutput_apply]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem finrank_range_localOutput :
    finrank F (LinearMap.range (localOutput d)) =
      finrank F (labelSpan (F := F) d.c (canonicalLocal d)) := by
  rw [range_localOutput]

end Setup

/-- A second input annihilating the canonical space is a multiple of `e₆`. -/
theorem canonical_right_annihilator (y : Vec 8 F)
    (h : ∀ x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), zorn x y = 0) :
    y = y 6 • (Pi.single 6 1 : Vec 8 F) := by
  have h0 := h (Pi.single 0 1) ((mem_canonicalSingularThreeSpace _).mpr (by simp))
  have h1 := h (Pi.single 1 1) ((mem_canonicalSingularThreeSpace _).mpr (by simp))
  have h2 := h (Pi.single 2 1) ((mem_canonicalSingularThreeSpace _).mpr (by simp))
  have e (z : Vec 8 F) (hz : z = 0) (j : Fin 8) : z j = 0 := by rw [hz]; rfl
  have a0 := e _ h0 0; have a1 := e _ h0 1; have a2 := e _ h0 2; have a3 := e _ h0 3
  have b0 := e _ h1 0; have b1 := e _ h1 1
  have c0 := e _ h2 0
  simp [zorn] at a0 a1 a2 a3 b0 b1 c0
  funext j
  fin_cases j <;> simp [a0, a1, a2, a3, b0, b1, c0]

/-- An output covector killing all products with the canonical space is a multiple of `e₇`. -/
theorem canonical_output_annihilator (ζ : Vec 8 F)
    (h : ∀ x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), ∀ y, dot (zorn x y) ζ = 0) :
    ζ = ζ 7 • (Pi.single 7 1 : Vec 8 F) := by
  have hc (k : Fin 3) (j : Fin 8) := h (Pi.single (Fin.castLE (by omega) k) 1)
    ((mem_canonicalSingularThreeSpace _).mpr (by fin_cases k <;> simp)) (Pi.single j 1)
  have t0 := hc 0 0; have t1 := hc 0 1; have t2 := hc 0 2; have t3 := hc 0 3
  have t5 := hc 1 3; have t6 := hc 1 2; have t4 := hc 2 3
  simp [zorn, dot, Fin.sum_univ_succ] at t0 t1 t2 t3 t4 t5 t6
  funext j
  fin_cases j <;> simp [t0, t1, t2, t3, t4, t5, t6]

end OctonionRank
