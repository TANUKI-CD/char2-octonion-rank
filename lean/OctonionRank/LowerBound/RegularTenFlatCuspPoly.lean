import OctonionRank.LowerBound.RegularTenFlatCuspStatement

/-! Polynomial bookkeeping on the cuspidal quartic.  Given the parametrization of the
square-root columns (`CuspFrame`), every covector restricts to a polynomial of the space
`E = ⟨1 + κX, X², X³, X⁴⟩` (`cuspPoly`), and every relation-orthogonal label function is
`lamₜ² Q(τₜ)²` with `Q ∈ E`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- The member `e₀(1+κX) + e₁X² + e₂X³ + e₃X⁴` of the cuspidal section space. -/
noncomputable def cuspPoly (κ : F) (e : Vec 4 F) : F[X] :=
  C (e 0) * (1 + C κ * X) + C (e 1) * X ^ 2 + C (e 2) * X ^ 3 + C (e 3) * X ^ 4

theorem cuspPoly_eval (κ : F) (e : Vec 4 F) (τ : F) :
    (cuspPoly κ e).eval τ = dot e (cuspCurve κ τ) := by
  simp [cuspPoly, dot, cuspCurve, Fin.sum_univ_four]

theorem cuspPoly_natDegree (κ : F) (e : Vec 4 F) : (cuspPoly κ e).natDegree ≤ 4 := by
  unfold cuspPoly
  compute_degree

theorem cuspPoly_coeff_zero (κ : F) (e : Vec 4 F) : (cuspPoly κ e).coeff 0 = e 0 := by
  simp [cuspPoly, coeff_X_pow, coeff_X, coeff_one]

theorem cuspPoly_coeff_one (κ : F) (e : Vec 4 F) : (cuspPoly κ e).coeff 1 = κ * e 0 := by
  simp [cuspPoly, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul, mul_add]
  ring

theorem cuspPoly_add (κ : F) (e e' : Vec 4 F) :
    cuspPoly κ (e + e') = cuspPoly κ e + cuspPoly κ e' := by
  simp only [cuspPoly, Pi.add_apply, C_add]; ring

theorem cuspPoly_smul (κ c : F) (e : Vec 4 F) : cuspPoly κ (c • e) = C c * cuspPoly κ e := by
  simp only [cuspPoly, Pi.smul_apply, smul_eq_mul, C_mul]; ring

/-- A polynomial of degree below ten vanishing at ten distinct points vanishes. -/
theorem poly_eq_zero_of_ten {τ : Fin 10 → F} (hτ : Function.Injective τ) (p : F[X])
    (hp : p.natDegree < 10) (hz : ∀ t, p.eval (τ t) = 0) : p = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hτ hz (by simpa using hp)

/-- The parametrization data of the cuspidal normal form for paired data `P`. -/
structure CuspFrame [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) where
  c : Fin 4 → Vec 4 F
  κ : F
  τ : Fin 10 → F
  lam : Fin 10 → F
  indep : LinearIndependent F c
  inj : Function.Injective τ
  ne : ∀ t, τ t ≠ 0
  curve : ∀ t k, dot (c k) (P.r t) = lam t * cuspCurve κ (τ t) k

namespace CuspFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P)

/-- Every covector restricts to a cuspidal polynomial along the columns. -/
theorem exists_poly (φ : Vec 4 F) :
    ∃ e : Vec 4 F, ∀ t, dot φ (P.r t) = Q.lam t * (cuspPoly Q.κ e).eval (Q.τ t) := by
  let b := basisOfLinearIndependentOfCardEqFinrank Q.indep
    (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hφ : φ = ∑ k, b.repr φ k • Q.c k := by
    conv_lhs => rw [← b.sum_repr φ]
    simp [b]
  refine ⟨fun k => b.repr φ k, fun t => ?_⟩
  have hdot : dot φ (P.r t) = ∑ k, b.repr φ k * dot (Q.c k) (P.r t) := by
    conv_lhs => rw [hφ]
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hdot, cuspPoly_eval, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Q.curve]; ring

theorem w_ne_zero (t : Fin 10) : P.w t ≠ 0 := by
  intro hw
  classical
  obtain ⟨S, hSsub, hS⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (Finset.univ.erase t).card by simp)
  have htS : t ∉ S := fun h => by simpa using hSsub h
  let H : Submodule F (Vec 4 F) := Submodule.span F ((S.image P.w : Finset (Vec 4 F)) : Set (Vec 4 F))
  have hH : finrank F H < 4 := by
    have := finrank_span_finset_le_card (R := F) (S.image P.w)
    have h2 := Finset.card_image_le (s := S) (f := P.w)
    change finrank F H ≤ _ at this
    omega
  obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec H hH
  apply P.w_four hl (insert t S) (by rw [Finset.card_insert_of_notMem htS, hS])
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hs
  · rw [hw]; simp [dot]
  · exact hperp _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))

theorem r_ne_zero (t : Fin 10) : P.r t ≠ 0 := by
  intro h
  apply w_ne_zero (P := P) t
  funext k
  rw [← P.r_sq, h]; simp

theorem lam_ne_zero (t : Fin 10) : Q.lam t ≠ 0 := by
  intro h0
  apply r_ne_zero (P := P) t
  funext i
  obtain ⟨e, he⟩ := Q.exists_poly (Pi.single i 1)
  have := he t
  rw [h0, zero_mul, dot_single_left'] at this
  exact this

/-- Every relation-orthogonal label function is `lamₜ² Q(τₜ)²` for a cuspidal `Q`. -/
theorem rel_poly (f : Fin 10 → F) (hf : ∀ v : Vec 6 F, ∑ t, f t * dot (P.α t) v = 0) :
    ∃ e : Vec 4 F, ∀ t, f t = Q.lam t ^ 2 * ((cuspPoly Q.κ e).eval (Q.τ t)) ^ 2 := by
  obtain ⟨c, hc⟩ := P.exists_w_coeff f hf
  obtain ⟨e, he⟩ := Q.exists_poly (vecSqrt c)
  refine ⟨e, fun t => ?_⟩
  rw [hc t, ← mul_pow, ← he t, dot_vecSqrt_sq, dot]
  exact Finset.sum_congr rfl fun k _ => by rw [P.r_sq]

end CuspFrame

end OctonionRank
