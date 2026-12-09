import OctonionRank.LowerBound.SpinFrame

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Four labeled terms resolving a block projection have all their factors in
that block, in opposing dual bases. -/
theorem spin_four_terms_resolving_top
    (b : Fin 4 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 4 → Vec 4 F × Vec 4 F)
    (h : ∀ u v : Vec 4 F, (∑ i, b i (u,v) • c i) = (u,0)) :
    ∃ e : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i, c i = (e (Pi.single i 1), 0)) ∧
      ∀ i u v, b i (u,v) = e.symm u i := by
  classical
  let C := (Pi.basisFun F (Fin 4)).constr F c
  let P := (LinearMap.fst F (Vec 4 F) (Vec 4 F)).comp C
  let Q := (LinearMap.snd F (Vec 4 F) (Vec 4 F)).comp C
  let B := LinearMap.pi b
  have hC (t : Vec 4 F) : C t = ∑ i, t i • c i := by
    simp [C]
  have hCB (u v : Vec 4 F) : C (B (u,v)) = (u,0) := by
    rw [hC]
    exact h u v
  have hP (u v : Vec 4 F) : P (B (u,v)) = u := congrArg Prod.fst (hCB u v)
  have hQ (u v : Vec 4 F) : Q (B (u,v)) = 0 := congrArg Prod.snd (hCB u v)
  have hPsur : Function.Surjective P := fun u => ⟨B (u,0), hP u 0⟩
  have hPinj : Function.Injective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hPsur
  let e := LinearEquiv.ofBijective P ⟨hPinj,hPsur⟩
  have hB (u v : Vec 4 F) : B (u,v) = e.symm u := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hP u v
  have hQzero (t : Vec 4 F) : Q t = 0 := by
    have he := hQ (e t) 0
    rwa [hB, e.symm_apply_apply] at he
  refine ⟨e, fun i => ?_, fun i u v => congrFun (hB u v) i⟩
  have he : C (Pi.single i 1) = c i := by
    rw [hC]
    simp [Pi.single_apply, ite_smul]
  have hC₁ := congrArg Prod.fst he
  have hC₂ := congrArg Prod.snd he
  apply Prod.ext
  · exact hC₁.symm
  · exact hC₂.symm.trans (hQzero (Pi.single i 1))

def spinCoordinateScaling (δ : Vec 4 F) : Vec 4 F →ₗ[F] Vec 4 F where
  toFun u i := δ i * u i
  map_add' u v := by funext i; exact mul_add _ _ _
  map_smul' s u := by funext i; change δ i * (s * u i) = s * (δ i * u i); ring

def spinBasisScaling (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ : Vec 4 F) : Vec 4 F →ₗ[F] Vec 4 F :=
  e.toLinearMap.comp ((spinCoordinateScaling δ).comp e.symm.toLinearMap)

theorem spinBasisScaling_apply (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ : Vec 4 F) (u : Vec 4 F) :
    spinBasisScaling e δ (e u) = e (fun i => δ i * u i) := by
  change e (spinCoordinateScaling δ (e.symm (e u))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Matching the four bridge terms to the off-diagonal identities determines
the diagonal pure factors and the common kernel of the bridge evaluations. -/
theorem spin_bridge_factorization [CharP F 2]
    (e f : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (P Q R S : Vec 4 F →ₗ[F] Vec 4 F)
    (h : ∀ u v : Vec 4 F,
      (spinBasisScaling e α u + P (R u + S v),
        spinBasisScaling f β v + Q (R u + S v)) = (v,u)) :
    ∃ D : Vec 4 F ≃ₗ[F] Vec 4 F,
      D.toLinearMap = spinBasisScaling e α ∧
      D.symm.toLinearMap = spinBasisScaling f β ∧
      ∀ u v, R u + S v = 0 ↔ v = D u := by
  have hPS (v : Vec 4 F) : P (S v) = v := by simpa using congrArg Prod.fst (h 0 v)
  have hQR (u : Vec 4 F) : Q (R u) = u := by simpa using congrArg Prod.snd (h u 0)
  have hP : Function.Bijective P := by
    have hs : Function.Surjective P := fun v => ⟨S v, hPS v⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩
  have hQ : Function.Bijective Q := by
    have hs : Function.Surjective Q := fun u => ⟨R u, hQR u⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩
  let P' := LinearEquiv.ofBijective P hP
  let Q' := LinearEquiv.ofBijective Q hQ
  let D := Q'.symm.trans P'
  have hS (v : Vec 4 F) : S v = P'.symm v := by
    apply P'.injective
    rw [P'.apply_symm_apply]
    exact hPS v
  have hR (u : Vec 4 F) : R u = Q'.symm u := by
    apply Q'.injective
    rw [Q'.apply_symm_apply]
    exact hQR u
  have hNeg (w : Vec 4 F) : -w = w := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    funext j
    change -(w j) = w j
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← two_mul, hTwo, zero_mul]
  have hDA : D.toLinearMap = spinBasisScaling e α := by
    apply LinearMap.ext
    intro u
    have he : spinBasisScaling e α u + P (R u) = 0 := by
      simpa using congrArg Prod.fst (h u 0)
    have he' := eq_neg_of_add_eq_zero_right he
    rw [hNeg, hR] at he'
    exact he'
  have hDB : D.symm.toLinearMap = spinBasisScaling f β := by
    apply LinearMap.ext
    intro v
    have he : spinBasisScaling f β v + Q (S v) = 0 := by
      simpa using congrArg Prod.snd (h 0 v)
    have he' := eq_neg_of_add_eq_zero_right he
    rw [hNeg, hS] at he'
    exact he'
  refine ⟨D, hDA, hDB, fun u v => ?_⟩
  rw [hR, hS]
  constructor
  · intro hz
    have he := eq_neg_of_add_eq_zero_left hz
    rw [hNeg] at he
    change v = P' (Q'.symm u)
    rw [he, P'.apply_symm_apply]
  · intro hz
    change v = P' (Q'.symm u) at hz
    rw [hz, P'.symm_apply_apply]
    simpa only [hNeg] using add_neg_cancel (Q'.symm u)

/-- If all short-block covectors outside a pure pair vanish, a nonzero
vector on the bridge graph must have a nonzero evaluation in each pair. -/
theorem spin_graph_hits_both_pairs
    (D e f : Vec 4 F ≃ₗ[F] Vec 4 F) (A B : Finset (Fin 4))
    {u v : Vec 4 F} (hg : v = D u) (hNe : (u,v) ≠ 0)
    (hA : ∀ i ∉ A, e.symm u i = 0) (hB : ∀ i ∉ B, f.symm v i = 0) :
    (∃ i ∈ A, e.symm u i ≠ 0) ∧ (∃ i ∈ B, f.symm v i ≠ 0) := by
  classical
  constructor
  · by_contra! h
    have h0 : e.symm u = 0 := funext (fun i => if hi : i ∈ A then h i hi else hA i hi)
    have hu : u = 0 := e.symm.injective (h0.trans (map_zero _).symm)
    exact hNe (Prod.ext hu (by rw [hg, hu, map_zero]; rfl))
  · by_contra! h
    have h0 : f.symm v = 0 := funext (fun i => if hi : i ∈ B then h i hi else hB i hi)
    have hv : v = 0 := f.symm.injective (h0.trans (map_zero _).symm)
    have hu : u = 0 := D.injective (hg.symm.trans (hv.trans (map_zero _).symm))
    exact hNe (Prod.ext hu hv)

theorem finrank_spin_eigenspace (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ : Vec 4 F) (t : F)
    [DecidableEq F] :
    finrank F (spinBasisScaling e δ - t • LinearMap.id).ker =
      (Finset.univ.filter fun i => δ i = t).card := by
  let A := Finset.univ.filter fun i => δ i = t
  let U := Pi.spanSubset F (A : Set (Fin 4))
  have hMap : U.map e.toLinearMap = (spinBasisScaling e δ - t • LinearMap.id).ker := by
    ext x
    obtain ⟨u, rfl⟩ := e.surjective x
    have hm : e u ∈ U.map e.toLinearMap ↔ u ∈ U := by
      constructor
      · rintro ⟨v, hv, hvu⟩
        exact e.injective hvu ▸ hv
      · intro hu
        exact ⟨u, hu, rfl⟩
    rw [hm, LinearMap.mem_ker]
    change u ∈ U ↔ spinBasisScaling e δ (e u) - t • e u = 0
    rw [sub_eq_zero, spinBasisScaling_apply, ← map_smul, e.injective.eq_iff]
    change u ∈ Pi.spanSubset F (A : Set (Fin 4)) ↔ _
    rw [Pi.mem_spanSubset_iff]
    constructor
    · intro h
      funext i
      by_cases hi : δ i = t
      · simp [hi]
      · have hz := h i (by simpa [A] using hi)
        simp [hz]
    · intro h i hi
      have he : (δ i - t) * u i = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact congrFun h i
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by simpa [A] using hi))
  rw [← hMap, ← (Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq]
  change finrank F (Pi.spanSubset F (A : Set (Fin 4))) = _
  rw [Pi.dim_spanSubset, Set.ncard_coe_finset]

theorem spin_inverse_eigenvalue_counts [DecidableEq F]
    (D e f : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (hD : D.toLinearMap = spinBasisScaling e α) (hInv : D.symm.toLinearMap = spinBasisScaling f β)
    (t : F) (ht : t ≠ 0) :
    (Finset.univ.filter fun i => α i = t).card =
      (Finset.univ.filter fun i => β i = t⁻¹).card := by
  rw [← finrank_spin_eigenspace e α t, ← finrank_spin_eigenspace f β t⁻¹, ← hD, ← hInv]
  apply congrArg (fun K : Submodule F (Vec 4 F) => finrank F K)
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change D v - t • v = 0 ↔ D.symm v - t⁻¹ • v = 0
  rw [sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    apply D.injective
    rw [D.apply_symm_apply, map_smul, h, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · intro h
    apply D.symm.injective
    rw [D.symm_apply_apply, map_smul, h, smul_smul, mul_inv_cancel₀ ht, one_smul]

theorem spin_conic_pure_roots [CharP F 2] [DecidableEq F]
    (D e f : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (hD : D.toLinearMap = spinBasisScaling e α) (hInv : D.symm.toLinearMap = spinBasisScaling f β)
    (t : F) (ht : t ≠ 0) :
    (Finset.univ.filter fun i => t ^ 2 + α i * t = 0).card =
      (Finset.univ.filter fun i => 1 + β i * t = 0).card := by
  have hNeg (a : F) : -a = a := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← two_mul, hTwo, zero_mul]
  have hA : (Finset.univ.filter fun i => t ^ 2 + α i * t = 0) =
      (Finset.univ.filter fun i => α i = t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_two, ← add_mul,
      mul_eq_zero, ht, or_false]
    rw [add_eq_zero_iff_eq_neg, hNeg, eq_comm]
  have hB : (Finset.univ.filter fun i => 1 + β i * t = 0) =
      (Finset.univ.filter fun i => β i = t⁻¹) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [add_comm (1 : F), add_eq_zero_iff_eq_neg, hNeg, ← eq_div_iff ht, one_div]
  rw [hA, hB]
  exact spin_inverse_eigenvalue_counts D e f α β hD hInv t ht

end OctonionRank
