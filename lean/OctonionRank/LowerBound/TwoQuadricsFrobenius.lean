import OctonionRank.LowerBound.TwoQuadricsForms

/-! A Frobenius fixed-point count.  Let `M` be invertible and `N` arbitrary `4 × 4` matrices over a
field of characteristic two.  The map `r ↦ M⁻¹ (N r)^[2]` is semilinear for the Frobenius, so its
projective fixed points with nonzero eigenvalue, written in a basis of four of them, have all
coordinates in `{0, λ}`.  In particular no six vectors, every four of them independent, satisfy
`M r = κ (N r)^[2]` with `κ ≠ 0`: the fifth and sixth would both be proportional to the sum of the
first four. -/

namespace OctonionRank

open Matrix

variable {F : Type*} [Field F] [CharP F 2]

/-- Coordinatewise square of a vector. -/
def sqVec (v : Vec 4 F) : Vec 4 F := fun k => v k ^ 2

theorem sqVec_sum (c : Fin 4 → F) (v : Fin 4 → Vec 4 F) :
    sqVec (∑ i, c i • v i) = ∑ i, c i ^ 2 • sqVec (v i) := by
  funext k
  simp only [sqVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_sq_char_two]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [CharP F 2] in
theorem vecMul_of_eq_sum (c : Fin 4 → F) (b : Fin 4 → Vec 4 F) :
    c ᵥ* Matrix.of b = ∑ i, c i • b i := by
  funext k
  simp [vecMul, dotProduct, Finset.sum_apply]

omit [CharP F 2] in
theorem mulVec_cancel {M : Matrix (Fin 4) (Fin 4) F} (hM : M.det ≠ 0) {x y : Vec 4 F}
    (h : M *ᵥ x = M *ᵥ y) : x = y := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have := congrArg (fun z => M⁻¹ *ᵥ z) h
  simpa [mulVec_mulVec, nonsing_inv_mul M hu] using this

omit [CharP F 2] in
theorem vecMul_cancel {B : Matrix (Fin 4) (Fin 4) F} (hB : B.det ≠ 0) {x y : Fin 4 → F}
    (h : x ᵥ* B = y ᵥ* B) : x = y := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have := congrArg (fun z => z ᵥ* B⁻¹) h
  simpa [vecMul_vecMul, mul_nonsing_inv B hu] using this

/-- Coordinates of a fixed point in a basis of fixed points lie in `{0, κᵢ/κ}`. -/
theorem frobenius_fixed_coeff {M N : Matrix (Fin 4) (Fin 4) F} (hM : M.det ≠ 0)
    (b : Fin 4 → Vec 4 F) (hb : (Matrix.of b).det ≠ 0) (κb : Fin 4 → F) (hκb : ∀ i, κb i ≠ 0)
    (hrb : ∀ i, M *ᵥ b i = κb i • sqVec (N *ᵥ b i)) {r : Vec 4 F} {κ : F} (hκ : κ ≠ 0)
    (hr : M *ᵥ r = κ • sqVec (N *ᵥ r)) (c : Fin 4 → F) (hc : r = ∑ i, c i • b i) (i : Fin 4) :
    c i = 0 ∨ c i = κb i / κ := by
  have hNr : N *ᵥ r = ∑ i, c i • (N *ᵥ b i) := by
    rw [hc, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => mulVec_smul _ _ _
  have hsq : ∀ i, sqVec (N *ᵥ b i) = (κb i)⁻¹ • (M *ᵥ b i) := by
    intro i
    rw [hrb i, smul_smul, inv_mul_cancel₀ (hκb i), one_smul]
  have h1 : M *ᵥ r = M *ᵥ ∑ i, (κ * c i ^ 2 / κb i) • b i := by
    rw [hr, hNr, sqVec_sum, mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsq i, mulVec_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  have h2 := mulVec_cancel hM h1
  rw [hc, ← vecMul_of_eq_sum, ← vecMul_of_eq_sum] at h2
  have h3 : c i = κ * c i ^ 2 / κb i := congrFun (vecMul_cancel hb h2) i
  have h4 : c i * κb i = κ * c i ^ 2 := by
    rw [eq_div_iff (hκb i)] at h3
    exact h3
  by_cases h0 : c i = 0
  · exact Or.inl h0
  · right
    rw [eq_div_iff hκ]
    have h5 : c i * (κb i - c i * κ) = 0 := by linear_combination h4
    have := (mul_eq_zero.mp h5).resolve_left h0
    linear_combination -this

/-- The fourth-coordinate replacement used to test independence. -/
theorem update_injective (e : Fin 4 → Fin 6) (he : Function.Injective e) (x : Fin 6)
    (hx : ∀ i, e i ≠ x) (j : Fin 4) : Function.Injective (Function.update e j x) := by
  intro a b hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · subst ha
    simp only [Function.update_self, Function.update_of_ne hb] at hab
    exact absurd hab.symm (hx b)
  · subst hb
    simp only [Function.update_self, Function.update_of_ne ha] at hab
    exact absurd hab (hx a)
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact he hab

/-- No six vectors, every four independent, are fixed points of `r ↦ M⁻¹ (N r)^[2]` with nonzero
eigenvalues. -/
theorem frobenius_fixed_six {M N : Matrix (Fin 4) (Fin 4) F} (hM : M.det ≠ 0)
    (r : Fin 6 → Vec 4 F) (κ : Fin 6 → F) (hκ : ∀ t, κ t ≠ 0)
    (hrel : ∀ t, M *ᵥ r t = κ t • sqVec (N *ᵥ r t))
    (hgen : ∀ f : Fin 4 → Fin 6, Function.Injective f → (Matrix.of fun i => r (f i)).det ≠ 0) :
    False := by
  let e : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  have he : Function.Injective e := by decide
  let b : Fin 4 → Vec 4 F := fun i => r (e i)
  have hb : (Matrix.of b).det ≠ 0 := hgen e he
  have hu : IsUnit (Matrix.of b).det := isUnit_iff_ne_zero.mpr hb
  -- coordinates of the fifth and sixth vectors
  have hcoord : ∀ x : Fin 6, (∀ i, e i ≠ x) → ∀ i,
      (r x ᵥ* (Matrix.of b)⁻¹) i = κ (e i) / κ x := by
    intro x hx i
    set c := r x ᵥ* (Matrix.of b)⁻¹ with hcdef
    have hc : r x = ∑ i, c i • b i := by
      rw [← vecMul_of_eq_sum, hcdef, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
    rcases frobenius_fixed_coeff hM b hb (fun i => κ (e i)) (fun i => hκ _)
      (fun i => hrel (e i)) (hκ x) (hrel x) c hc i with h0 | h1
    · exfalso
      apply hgen _ (update_injective e he x hx i)
      rw [← exists_vecMul_eq_zero_iff]
      refine ⟨Function.update c i (-1), fun h => by simpa using congrFun h i, ?_⟩
      rw [vecMul_of_eq_sum]
      have hrow : ∀ k, (fun j => r (Function.update e i x j)) k = Function.update b i (r x) k := by
        intro k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, b]
      simp only at hrow ⊢
      have hsum : ∑ k, Function.update c i (-1) k • Function.update b i (r x) k =
          ∑ k, Function.update (fun k => c k • b k) i (-(r x)) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      simp only [hrow]
      rw [hsum, Finset.sum_update_of_mem (Finset.mem_univ i)]
      have hs : ∑ k ∈ Finset.univ \ {i}, c k • b k = r x := by
        rw [hc, ← Finset.sum_sdiff (Finset.subset_univ {i})]
        simp [h0]
      rw [hs]; simp
    · exact h1
  have h4 : ∀ i, e i ≠ (4 : Fin 6) := by decide
  have h5 : ∀ i, e i ≠ (5 : Fin 6) := by decide
  have hr4 : r 4 = ∑ i, (κ (e i) / κ 4) • b i := by
    rw [← vecMul_of_eq_sum, ← funext (hcoord 4 h4), vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have hr5 : r 5 = ∑ i, (κ (e i) / κ 5) • b i := by
    rw [← vecMul_of_eq_sum, ← funext (hcoord 5 h5), vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have hprop : r 5 = (κ 4 / κ 5) • r 4 := by
    rw [hr5, hr4, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    field_simp [hκ 4, hκ 5]
  let f : Fin 4 → Fin 6 := ![4, 5, 0, 1]
  apply hgen f (by decide)
  rw [← exists_vecMul_eq_zero_iff]
  refine ⟨![κ 4 / κ 5, -1, 0, 0], fun h => by simpa using congrFun h 1, ?_⟩
  rw [vecMul_of_eq_sum]
  simp [Fin.sum_univ_four, f, hprop]

end OctonionRank
