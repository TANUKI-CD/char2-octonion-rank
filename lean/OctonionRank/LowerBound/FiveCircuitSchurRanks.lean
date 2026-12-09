import OctonionRank.LowerBound.FiveCircuitSchur

/-! Rank estimates for the two sides of the polarized Schur inequality.

`schur_comparison_rank_add_le` bounds the rank of the Gale comparison `K0` using the kernel of
the completed slice `C ∘ D' ∘ B`, where `D'` replaces every inactive weight by one.
`schur_lead_rank_ge` bounds the leading numerator `X0` from below by the rank of `G0`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- The base weights with every inactive weight replaced by one. -/
noncomputable def completedWeights [DecidableEq F] (a : ι → F) : ι → F :=
  fun i => if a i = 0 then 1 else a i

theorem completedWeights_ne_zero [DecidableEq F] (a : ι → F) (i : ι) :
    completedWeights a i ≠ 0 := by
  unfold completedWeights
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem termDiagonal_completed_injective [DecidableEq F] (a : ι → F) :
    Function.Injective (termDiagonal (completedWeights a)) := by
  intro u v h
  funext i
  have hi := congrFun h i
  change completedWeights a i * u i = completedWeights a i * v i at hi
  exact mul_left_cancel₀ (completedWeights_ne_zero a i) hi

theorem finrank_range_add_finrank_ker_le_of_le {U V : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup V] [Module F V] (f : U →ₗ[F] V) (S : Submodule F U)
    (hS : S ≤ LinearMap.ker f) :
    finrank F (LinearMap.range f) + finrank F S ≤ finrank F U := by
  have h := f.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hS
  omega

/-- **Gale comparison bound.** If `B` is injective and every inactive label either has its
coordinate vector in `range B` or a zero coordinate on `ker C`, then
`rank K0 + dim ker (C ∘ D' ∘ B) ≤ dim ker C`. -/
theorem schur_comparison_rank_add_le [DecidableEq F] [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (hB : Function.Injective B)
    (hJ : ∀ j, a j = 0 → Pi.single j 1 ∈ LinearMap.range B ∨ ∀ u ∈ LinearMap.ker C, u j = 0) :
    finrank F (LinearMap.range (schurComparison B C a)) +
        finrank F (LinearMap.ker (C ∘ₗ termDiagonal (completedWeights a) ∘ₗ B)) ≤
      finrank F (LinearMap.ker C) := by
  set D' := termDiagonal (completedWeights a)
  set K := LinearMap.ker (C ∘ₗ D' ∘ₗ B)
  -- the image of `K` in `ker C`
  let f : K →ₗ[F] LinearMap.ker C :=
    LinearMap.codRestrict (LinearMap.ker C) ((D' ∘ₗ B) ∘ₗ K.subtype) (fun y => y.2)
  have hf : Function.Injective f := by
    intro y y' h
    have h' := congrArg Subtype.val h
    change D' (B y) = D' (B y') at h'
    exact Subtype.val_injective (hB (termDiagonal_completed_injective a h'))
  have hKill : LinearMap.range f ≤ LinearMap.ker (schurComparison B C a) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change (LinearMap.range B).mkQ (termDiagonal (fun i => (a i)⁻¹) (D' (B y))) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hu : C (D' (B y)) = 0 := y.2
    -- `P (D' (B y)) = B y - (inactive part of B y)`
    have hEq : termDiagonal (fun i => (a i)⁻¹) (D' (B y)) =
        B y - ∑ j ∈ Finset.univ.filter (fun j => a j = 0), B y j • Pi.single j (1 : F) := by
      funext i
      rw [Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      change (a i)⁻¹ * (completedWeights a i * B y i) = _
      unfold completedWeights
      by_cases h : a i = 0
      · simp [h]
      · simp [h]
    rw [hEq]
    refine Submodule.sub_mem _ ⟨y, rfl⟩ (Submodule.sum_mem _ fun j hj => ?_)
    rcases hJ j (Finset.mem_filter.mp hj).2 with h | h
    · exact Submodule.smul_mem _ _ h
    · have h0 := h _ hu
      change completedWeights a j * B y j = 0 at h0
      rw [(mul_eq_zero.mp h0).resolve_left (completedWeights_ne_zero a j), zero_smul]
      exact Submodule.zero_mem _
  have hK : finrank F (LinearMap.range f) = finrank F K := LinearMap.finrank_range_of_inj hf
  have := finrank_range_add_finrank_ker_le_of_le (schurComparison B C a) _ hKill
  omega

/-- The completed slice has a large kernel when the inactive output columns lie in the image
of the base slice. -/
theorem completed_slice_kernel_ge_of_columns [DecidableEq F] [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F)
    (hCol : ∀ j, a j = 0 → C (Pi.single j 1) ∈ LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B)) :
    finrank F (LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B)) +
        finrank F (LinearMap.ker (C ∘ₗ termDiagonal (completedWeights a) ∘ₗ B)) ≥
      finrank F Y := by
  have hRange : LinearMap.range (C ∘ₗ termDiagonal (completedWeights a) ∘ₗ B) ≤
      LinearMap.range (C ∘ₗ termDiagonal a ∘ₗ B) := by
    rintro _ ⟨y, rfl⟩
    have hSplit : termDiagonal (completedWeights a) (B y) = termDiagonal a (B y) +
        ∑ j ∈ Finset.univ.filter (fun j => a j = 0), B y j • Pi.single j (1 : F) := by
      funext i
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      change completedWeights a i * B y i = a i * B y i + _
      unfold completedWeights
      by_cases h : a i = 0 <;> simp [h]
    change C (termDiagonal (completedWeights a) (B y)) ∈ _
    rw [hSplit, map_add, map_sum]
    refine Submodule.add_mem _ ⟨y, rfl⟩ (Submodule.sum_mem _ fun j hj => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hCol j (Finset.mem_filter.mp hj).2)
  have h1 := (C ∘ₗ termDiagonal (completedWeights a) ∘ₗ B).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono hRange
  omega

/-- The completed slice kernel contains the base kernel when every inactive label vanishes
on that kernel. -/
theorem completed_slice_kernel_ge_of_vanishing [DecidableEq F] [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F)
    (hVan : ∀ j, a j = 0 → ∀ y ∈ LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B), B y j = 0) :
    finrank F (LinearMap.ker (C ∘ₗ termDiagonal a ∘ₗ B)) ≤
      finrank F (LinearMap.ker (C ∘ₗ termDiagonal (completedWeights a) ∘ₗ B)) := by
  apply Submodule.finrank_mono
  intro y hy
  have hEq : termDiagonal (completedWeights a) (B y) = termDiagonal a (B y) := by
    funext i
    change completedWeights a i * B y i = a i * B y i
    unfold completedWeights
    by_cases h : a i = 0
    · simp [h, hVan i h y hy]
    · simp [h]
  rw [LinearMap.mem_ker] at hy ⊢
  change C (termDiagonal (completedWeights a) (B y)) = 0
  rw [hEq]
  exact hy

/-- The kernel of `D ∘ B` is at most the number of inactive labels when `B` is injective. -/
theorem finrank_ker_diagonal_comp_le [DecidableEq F] [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (a : ι → F) (hB : Function.Injective B) :
    finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) ≤
      (Finset.univ.filter (fun j => a j = 0)).card := by
  set J := Finset.univ.filter (fun j => a j = 0)
  let g : LinearMap.ker (termDiagonal a ∘ₗ B) →ₗ[F] (J → F) :=
    (LinearMap.pi fun j : J => LinearMap.proj (R := F) (φ := fun _ : ι => F) j.1) ∘ₗ B ∘ₗ
      (LinearMap.ker (termDiagonal a ∘ₗ B)).subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.val_injective
    apply hB
    simp only [ZeroMemClass.coe_zero, map_zero]
    funext i
    by_cases h : a i = 0
    · have := congrFun hy ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      exact this
    · have hy' := congrFun (LinearMap.mem_ker.mp y.2) i
      change a i * B y i = 0 at hy'
      exact (mul_eq_zero.mp hy').resolve_left h
  have := LinearMap.finrank_le_finrank_of_injective hg
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- **Leading numerator bound.** If `C ∘ D` is surjective then
`rank G0 ≤ rank X0 + dim ker (D ∘ B)`. -/
theorem schur_lead_rank_ge [FiniteDimensional F Y]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (G0 : Z →ₗ[F] Y)
    (hCD : Function.Surjective (C ∘ₗ termDiagonal a)) :
    finrank F (LinearMap.range G0) ≤
      finrank F (LinearMap.range (schurLead B C a G0)) +
        finrank F (LinearMap.ker (termDiagonal a ∘ₗ B)) := by
  set f := termDiagonal a ∘ₗ B
  have hRange : LinearMap.range (schurLead B C a G0) = (LinearMap.range G0).map f := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨-G0 (C (termDiagonal a v)), ⟨-(C (termDiagonal a v)), map_neg _ _⟩, ?_⟩
      simp [f]
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨v, hv⟩ := hCD z
      refine ⟨-v, ?_⟩
      change -termDiagonal a (B (G0 (C (termDiagonal a (-v))))) = f (G0 z)
      simp only [map_neg, neg_neg]
      change termDiagonal a (B (G0 ((C ∘ₗ termDiagonal a) v))) = _
      rw [hv]
      rfl
  let g := f.domRestrict (LinearMap.range G0)
  have h1 := g.finrank_range_add_finrank_ker
  have h2 : LinearMap.range g = (LinearMap.range G0).map f := LinearMap.range_domRestrict _ _
  have h3 : finrank F (LinearMap.ker g) ≤ finrank F (LinearMap.ker f) := by
    let e : LinearMap.ker g →ₗ[F] LinearMap.ker f :=
      LinearMap.codRestrict (LinearMap.ker f) ((LinearMap.range G0).subtype ∘ₗ
        (LinearMap.ker g).subtype) (fun y => by
          have := LinearMap.mem_ker.mp y.2
          exact LinearMap.mem_ker.mpr this)
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro y y' h
    have h' := congrArg Subtype.val h
    exact Subtype.val_injective (Subtype.val_injective h')
  rw [hRange, ← h2]
  omega

end OctonionRank
