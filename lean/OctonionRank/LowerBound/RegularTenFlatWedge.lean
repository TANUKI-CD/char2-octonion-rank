import OctonionRank.LowerBound.RegularTenFlatNoSquare

/-! Linear algebra of bivectors with a fixed factor (`a ∧ k⁴`) and their Hodge duals, in
characteristic two.  Alternating matrices are identified with alternating bilinear forms
on covectors through `bil`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The bilinear form of a matrix. -/
def bil (M : Matrix (Fin 4) (Fin 4) F) (u v : Vec 4 F) : F := ∑ i, ∑ j, u i * M i j * v j

/-- The bivector `a ∧ u` as an alternating matrix. -/
def wedge (a u : Vec 4 F) : Matrix (Fin 4) (Fin 4) F := RegularSide.polarPart (dyadMatrix a u)

theorem wedge_apply (a u : Vec 4 F) (i j : Fin 4) : wedge a u i j = a i * u j + a j * u i := rfl

/-- `M` vanishes on pairs of covectors annihilating `a`, i.e. `M ∈ a ∧ k⁴`. -/
def StarVanish (a : Vec 4 F) (M : Matrix (Fin 4) (Fin 4) F) : Prop :=
  ∀ φ ψ : Vec 4 F, dot φ a = 0 → dot ψ a = 0 → bil M φ ψ = 0

/-- The covector `a i₀ eⱼ - aⱼ e_{i₀}`, annihilating `a`. -/
def perpVec (a : Vec 4 F) (i₀ j : Fin 4) : Vec 4 F :=
  a i₀ • (Pi.single j 1 : Vec 4 F) - a j • (Pi.single i₀ 1 : Vec 4 F)

theorem bil_eq (M : Matrix (Fin 4) (Fin 4) F) (u v : Vec 4 F) :
    bil M u v = dot u (M.mulVec v) := by
  simp only [bil, dot, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem bil_sub_left (M : Matrix (Fin 4) (Fin 4) F) (u u' v : Vec 4 F) :
    bil M (u - u') v = bil M u v - bil M u' v := by
  simp only [bil, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem bil_sub_right (M : Matrix (Fin 4) (Fin 4) F) (u v v' : Vec 4 F) :
    bil M u (v - v') = bil M u v - bil M u v' := by
  simp only [bil, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bil_add_left (M : Matrix (Fin 4) (Fin 4) F) (u u' v : Vec 4 F) :
    bil M (u + u') v = bil M u v + bil M u' v := by
  simp only [bil, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem bil_add_right (M : Matrix (Fin 4) (Fin 4) F) (u v v' : Vec 4 F) :
    bil M u (v + v') = bil M u v + bil M u v' := by
  simp only [bil, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bil_smul_left (M : Matrix (Fin 4) (Fin 4) F) (c : F) (u v : Vec 4 F) :
    bil M (c • u) v = c * bil M u v := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem bil_smul_right (M : Matrix (Fin 4) (Fin 4) F) (c : F) (u v : Vec 4 F) :
    bil M u (c • v) = c * bil M u v := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bil_zero_left (M : Matrix (Fin 4) (Fin 4) F) (v : Vec 4 F) : bil M 0 v = 0 := by
  simp [bil]

theorem bil_zero_matrix (u v : Vec 4 F) : bil (0 : Matrix (Fin 4) (Fin 4) F) u v = 0 := by
  simp [bil]

theorem bil_single (M : Matrix (Fin 4) (Fin 4) F) (j k : Fin 4) :
    bil M (Pi.single j 1) (Pi.single k 1) = M j k := by
  simp [bil, Pi.single_apply]

theorem bil_smul_matrix (M : Matrix (Fin 4) (Fin 4) F) (c : F) (u v : Vec 4 F) :
    bil (c • M) u v = c * bil M u v := by
  simp only [bil, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bil_sub_matrix (M N : Matrix (Fin 4) (Fin 4) F) (u v : Vec 4 F) :
    bil (M - N) u v = bil M u v - bil N u v := by
  simp only [bil, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- The bilinear form of a weighted sum of dyads. -/
theorem bil_sum_dyads {ι : Type*} [Fintype ι] (c : ι → F) (p q : ι → Vec 4 F) (u v : Vec 4 F) :
    bil (fun i j => ∑ t, c t * p t i * q t j) u v = ∑ t, c t * (dot u (p t) * dot v (q t)) := by
  unfold bil dot
  calc ∑ i, ∑ j, u i * (∑ t, c t * p t i * q t j) * v j
      = ∑ i, ∑ j, ∑ t, c t * (u i * p t i * (v j * q t j)) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ t, ∑ j, c t * (u i * p t i * (v j * q t j)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, c t * (u i * p t i * (v j * q t j)) := Finset.sum_comm
    _ = ∑ t, c t * ((∑ i, u i * p t i) * ∑ j, v j * q t j) := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

theorem bil_alt_self [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (u : Vec 4 F) : bil M u u = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [bil, Fin.sum_univ_four, hM.1]
  rw [hM.2 1 0, hM.2 2 0, hM.2 3 0, hM.2 2 1, hM.2 3 1, hM.2 3 2]
  linear_combination (u 0 * u 1 * M 0 1 + u 0 * u 2 * M 0 2 + u 0 * u 3 * M 0 3 +
    u 1 * u 2 * M 1 2 + u 1 * u 3 * M 1 3 + u 2 * u 3 * M 2 3) * h2

theorem dot_perpVec (a : Vec 4 F) (i₀ j : Fin 4) : dot (perpVec a i₀ j) a = 0 := by
  simp only [perpVec, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem perpVec_self (a : Vec 4 F) (i₀ : Fin 4) : perpVec a i₀ i₀ = 0 := by
  simp [perpVec]

theorem bil_perpVec (M : Matrix (Fin 4) (Fin 4) F) (a : Vec 4 F) (i₀ j k : Fin 4) :
    bil M (perpVec a i₀ j) (perpVec a i₀ k) =
      a i₀ * a i₀ * M j k - a i₀ * a k * M j i₀ - a j * a i₀ * M i₀ k + a j * a k * M i₀ i₀ := by
  simp only [perpVec, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, bil_single]
  ring

theorem bil_wedge (a u φ ψ : Vec 4 F) :
    bil (wedge a u) φ ψ = dot u ψ * dot φ a + dot a ψ * dot φ u := by
  rw [bil_eq, wedge, dot_mulVec_polarPart]
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_comm_vec (u v : Vec 4 F) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem starVanish_wedge (a u : Vec 4 F) : StarVanish a (wedge a u) := by
  intro φ ψ hφ hψ
  rw [bil_wedge, hφ, dot_comm_vec a ψ, hψ]
  ring

theorem starVanish_zero (a : Vec 4 F) : StarVanish a (0 : Matrix (Fin 4) (Fin 4) F) :=
  fun φ ψ _ _ => bil_zero_matrix φ ψ

/-- The explicit wedge factorization of an alternating matrix vanishing on `a^⊥`. -/
theorem exists_wedge_of_perp [CharP F 2] {a : Vec 4 F} {i₀ : Fin 4} (hi₀ : a i₀ ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (h : ∀ j k, bil M (perpVec a i₀ j) (perpVec a i₀ k) = 0) : ∃ u, M = wedge a u := by
  refine ⟨fun j => M j i₀ / a i₀, ?_⟩
  ext j k
  have hjk := h j k
  rw [bil_perpVec, hM.1 i₀, hM.2 i₀ k] at hjk
  have key : a i₀ * (a i₀ * M j k - a k * M j i₀ - a j * M k i₀) = 0 := by
    linear_combination hjk
  have h' := (mul_eq_zero.mp key).resolve_left hi₀
  have e : M j k = (a k * M j i₀ + a j * M k i₀) / a i₀ := by
    rw [eq_div_iff hi₀]; linear_combination h'
  rw [e, wedge_apply]
  ring

theorem exists_ne_zero_coord {a : Vec 4 F} (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra! h; exact ha (funext h)

theorem starVanish_iff [CharP F 2] {a : Vec 4 F} (ha : a ≠ 0) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : IsAltMatrix M) : StarVanish a M ↔ ∃ u, M = wedge a u := by
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
    exact exists_wedge_of_perp hi₀ hM fun j k => h _ _ (dot_perpVec a i₀ j) (dot_perpVec a i₀ k)
  · rintro ⟨u, rfl⟩; exact starVanish_wedge a u

theorem wedge_isAlt [CharP F 2] (a u : Vec 4 F) : IsAltMatrix (wedge a u) :=
  polarPart_dyadMatrix_isAlt a u

theorem wedge_comm (a u : Vec 4 F) : wedge a u = wedge u a := by
  ext i j; simp only [wedge_apply]; ring

theorem wedge_mulVec (a u z : Vec 4 F) : (wedge a u).mulVec z = dot u z • a + dot a z • u :=
  dot_mulVec_polarPart a u z

/-- Two stars with independent centres meet in the line of `κ ∧ κ'`. -/
theorem star_inter [CharP F 2] {κ κ' : Vec 4 F} (hκ : PairIndependent κ κ')
    {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (h₁ : StarVanish κ M)
    (h₂ : StarVanish κ' M) : ∃ c : F, M = c • wedge κ κ' := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨u, rfl⟩ := (starVanish_iff hκ.left_ne_zero hM).mp h₁
  obtain ⟨u', hu'⟩ := (starVanish_iff hκ.right_ne_zero hM).mp h₂
  by_cases hp : PairIndependent κ' u'
  · obtain ⟨z, hz1, hz0⟩ := hp.symm.exists_dual
    have hv := congrArg (fun N : Matrix (Fin 4) (Fin 4) F => N.mulVec z) hu'
    simp only [wedge_mulVec, hz1, hz0, zero_smul, add_zero, one_smul] at hv
    -- hv : dot u z • κ + dot κ z • u = κ'
    by_cases hs : dot κ z = 0
    · exfalso
      apply hκ.not_proportional (dot u z)
      rw [← hv, hs, zero_smul, add_zero]
    · refine ⟨(dot κ z)⁻¹, ?_⟩
      ext i j
      have hi := congrFun hv i
      have hj := congrFun hv j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj
      simp only [wedge_apply, Matrix.smul_apply, smul_eq_mul, ← hi, ← hj]
      field_simp
      linear_combination (-(κ i * κ j * dot u z)) * h2
  · have h0 : wedge κ' u' = 0 := (not_pairIndependent_iff_polarPart hκ.right_ne_zero).mp hp
    rw [hu', h0]
    exact ⟨0, by simp⟩

/-- An alternating matrix whose Hodge dual lies in `b ∧ k⁴` kills `b`. -/
theorem mulVec_eq_zero_of_hodge_star [CharP F 2] {b : Vec 4 F} (hb : b ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (h : StarVanish b (hodgeAlt M)) :
    M.mulVec b = 0 := by
  obtain ⟨u, hu⟩ := (starVanish_iff hb (hodgeAlt_isAlt M)).mp h
  rw [← hodgeAlt_hodgeAlt hM, hu]
  exact hodgeAlt_wedge_mulVec b u

/-- A star bivector killing a vector not orthogonal to its centre vanishes. -/
theorem wedge_eq_zero_of_mulVec [CharP F 2] {a u b : Vec 4 F} (hab : dot a b ≠ 0)
    (h : (wedge a u).mulVec b = 0) : wedge a u = 0 := by
  have ha : a ≠ 0 := by rintro rfl; simp [dot] at hab
  rw [wedge, ← not_pairIndependent_iff_polarPart ha]
  intro hp
  apply hp.not_proportional (-(dot u b) / dot a b)
  funext i
  have hi := congrFun h i
  simp only [wedge_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination hi

/-- In characteristic two the alternating Hodge form of a wedge is the determinant. -/
theorem bil_hodge_wedge_det [CharP F 2] (a u φ ψ : Vec 4 F) :
    bil (hodgeAlt (wedge a u)) φ ψ = (Matrix.of ![a, u, φ, ψ]).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.sum_univ_zero]
  simp [bil, hodgeAlt, wedge_apply, Fin.sum_univ_four, Fin.succAbove, Fin.lt_def,
    CharTwo.neg_eq, CharTwo.sub_eq_add]
  ring

/-- The Hodge dual of `a ∧ u` lies in `b ∧ k⁴` when `a, u ⊥ b`. -/
theorem hodge_wedge_star [CharP F 2] {a u b : Vec 4 F} (hb : b ≠ 0) (ha : dot a b = 0)
    (hu : dot u b = 0) : StarVanish b (hodgeAlt (wedge a u)) := by
  intro φ ψ hφ hψ
  rw [bil_hodge_wedge_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨b, hb, ?_⟩
  have hrows : ∀ i, dot (![a, u, φ, ψ] i) b = 0 := by
    intro i; fin_cases i
    exacts [ha, hu, hφ, hψ]
  funext i
  exact hrows i

end OctonionRank
