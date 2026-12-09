import OctonionRank.LowerBound.RegularTenFlatWedge

/-! Common quadratic coordinates of the ten paired labels.  The relations
`∑ gₜ αₜ = 0` form a four-dimensional space; a basis gives the columns `wₜ ∈ k⁴`, and
`rₜ` is the coordinatewise square root.  `X v = ∑ αₜ(v) rₜ rₜᵀ` is alternating.  On a side
with a common factor `a`, the side form restricted to covectors annihilating `a` factors
through `X` (`side_root`). -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace RegularPairedData

variable (P : RegularPairedData F)

/-- The relation map `g ↦ ∑ gₜ αₜ`. -/
def relMap : (Fin 10 → F) →ₗ[F] (Fin 6 → F) where
  toFun g := ∑ t, g t • P.α t
  map_add' g h := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp [Finset.smul_sum, smul_smul]

/-- The space of relations among the label coefficients. -/
def relKer : Submodule F (Fin 10 → F) := LinearMap.ker P.relMap

theorem relMap_apply (g : Fin 10 → F) : P.relMap g = ∑ t, g t • P.α t := rfl

theorem dot_relMap (g : Fin 10 → F) (v : Vec 6 F) :
    dot (P.relMap g) v = ∑ t, g t * dot (P.α t) v := by
  simp only [relMap_apply, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; simp only [mul_assoc]

theorem mem_relKer {g : Fin 10 → F} :
    g ∈ P.relKer ↔ ∀ v : Vec 6 F, ∑ t, g t * dot (P.α t) v = 0 := by
  constructor
  · intro hg v
    rw [← dot_relMap, LinearMap.mem_ker.mp hg]
    simp [dot]
  · intro h
    apply LinearMap.mem_ker.mpr
    funext j
    have hj := h (Pi.single j 1)
    rw [← dot_relMap, dot_single_right] at hj
    exact hj

theorem relMap_surjective (hsix : ∀ S : Finset (Fin 10), S.card = 6 → ∀ v : Vec 6 F,
    (∀ t ∈ S, dot (P.α t) v = 0) → v = 0) : LinearMap.range P.relMap = ⊤ := by
  by_contra hne
  have hlt : finrank F (LinearMap.range P.relMap) < 6 := by
    have hle := Submodule.finrank_le (LinearMap.range P.relMap)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec _ hlt
  apply hl
  apply hsix (Finset.univ.filter fun t : Fin 10 => t.val < 6) (by decide)
  intro t _
  have hmem : P.α t ∈ LinearMap.range P.relMap :=
    ⟨Pi.single t 1, by simp [relMap_apply, Pi.single_apply]⟩
  rw [dot_comm']
  exact hperp _ hmem

theorem finrank_relKer [CharP F 2] : finrank F P.relKer = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker P.relMap
  rw [P.relMap_surjective P.six, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change 6 + finrank F P.relKer = 10 at h
  omega

/-- A basis of the relation space. -/
noncomputable def wBasis [CharP F 2] : Basis (Fin 4) F P.relKer :=
  Module.finBasisOfFinrankEq F P.relKer P.finrank_relKer

/-- The common quadratic columns. -/
noncomputable def w [CharP F 2] (t : Fin 10) : Vec 4 F := fun k => (P.wBasis k : Fin 10 → F) t

/-- Their coordinatewise square roots. -/
noncomputable def r [CharP F 2] [IsAlgClosed F] (t : Fin 10) : Vec 4 F := vecSqrt (P.w t)

theorem r_sq [CharP F 2] [IsAlgClosed F] (t : Fin 10) (k : Fin 4) : P.r t k ^ 2 = P.w t k :=
  vecSqrt_sq _ k

theorem w_rel [CharP F 2] (v : Vec 6 F) (k : Fin 4) :
    ∑ t, dot (P.α t) v * P.w t k = 0 := by
  have h := (P.mem_relKer.mp (P.wBasis k).2) v
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exists_w_coeff [CharP F 2] (g : Fin 10 → F)
    (hg : ∀ v : Vec 6 F, ∑ t, g t * dot (P.α t) v = 0) :
    ∃ c : Vec 4 F, ∀ t, g t = dot c (P.w t) := by
  let x : P.relKer := ⟨g, P.mem_relKer.mpr hg⟩
  refine ⟨fun k => P.wBasis.repr x k, fun t => ?_⟩
  have h := congrArg (fun y : P.relKer => (y : Fin 10 → F) t) (P.wBasis.sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  exact h.symm

theorem w_four [CharP F 2] {c : Vec 4 F} (hc : c ≠ 0) (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, dot c (P.w t) = 0) : False := by
  have hmem : ∀ v : Vec 6 F, ∑ t, dot c (P.w t) * dot (P.α t) v = 0 := by
    intro v
    simp only [dot, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    have h := P.w_rel v k
    calc ∑ t, c k * P.w t k * ∑ i, P.α t i * v i
        = c k * ∑ t, (∑ i, P.α t i * v i) * P.w t k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ t, (∑ i, P.α t i * v i) * P.w t k) = 0 from h, mul_zero]
  have hzero := P.plusSide.relation_eq_zero (fun t => dot c (P.w t)) hmem S hS hz
  apply hc
  have hli := Fintype.linearIndependent_iff.mp P.wBasis.linearIndependent c (by
    ext t
    have := congrFun hzero t
    simp only [Pi.zero_apply] at this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
    rw [← this]; rfl)
  funext k; exact hli k

/-- The alternating matrix `X v = ∑ αₜ(v) rₜ rₜᵀ`. -/
noncomputable def X [CharP F 2] [IsAlgClosed F] (v : Vec 6 F) : Matrix (Fin 4) (Fin 4) F :=
  fun i j => ∑ t, dot (P.α t) v * P.r t i * P.r t j

/-- `X` as a linear map. -/
noncomputable def XLin [CharP F 2] [IsAlgClosed F] : Vec 6 F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun := P.X
  map_add' v v' := by
    ext i j; simp only [X, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [dot]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    ext i j; simp only [X, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem XLin_apply [CharP F 2] [IsAlgClosed F] (v : Vec 6 F) : P.XLin v = P.X v := rfl

theorem X_isAlt [CharP F 2] [IsAlgClosed F] (v : Vec 6 F) : IsAltMatrix (P.X v) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [X]
    rw [← P.w_rel v i]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_assoc, ← pow_two, P.r_sq]
  · simp only [X]
    exact Finset.sum_congr rfl fun t _ => by ring

theorem bil_X [CharP F 2] [IsAlgClosed F] (v : Vec 6 F) (u u' : Vec 4 F) :
    bil (P.X v) u u' = ∑ t, dot (P.α t) v * (dot u (P.r t) * dot u' (P.r t)) :=
  bil_sum_dyads _ _ _ u u'

end RegularPairedData

theorem RegularSide.bil_A (s : RegularSide F) (v : Vec 6 F) (u u' : Vec 4 F) :
    bil (s.A v) u u' = ∑ t, dot (s.α t) v * (dot u (s.x t) * dot u' (s.y t)) := by
  have h : s.A v = fun i j => ∑ t, dot (s.α t) v * s.x t i * s.y t j := by
    ext i j; rw [← s.sum]
  rw [h, bil_sum_dyads]

/-- In characteristic two squaring is injective. -/
theorem eq_of_sq_eq_sq_char_two [CharP F 2] {a b : F} (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hs : (a - b) ^ 2 = 0 := by linear_combination h + (b ^ 2 - a * b) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs)

/-- Covectors annihilating a common factor give a symmetric pairing of the two factors. -/
theorem commonFactor_symm {a x y φ ψ : Vec 4 F} (ha : a ≠ 0)
    (hcf : PairIndependent x y → a ∈ Submodule.span F {x, y}) (hφ : dot φ a = 0)
    (hψ : dot ψ a = 0) : dot φ x * dot ψ y = dot ψ x * dot φ y := by
  by_cases hp : PairIndependent x y
  · obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp (hcf hp)
    have eφ : c * dot φ x + d * dot φ y = 0 := by
      rw [← hφ, ← hcd]; simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have eψ : c * dot ψ x + d * dot ψ y = 0 := by
      rw [← hψ, ← hcd]; simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 : c * (dot φ x * dot ψ y - dot ψ x * dot φ y) = 0 := by
      linear_combination dot ψ y * eφ - dot φ y * eψ
    have h2 : d * (dot φ x * dot ψ y - dot ψ x * dot φ y) = 0 := by
      linear_combination dot φ x * eψ - dot ψ x * eφ
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by
        rintro rfl; apply ha; rw [← hcd, hc]; simp
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hd)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc)
  · have hxy : ∀ i j, x i * y j = x j * y i := by
      intro i j; by_contra h; exact hp ⟨i, j, sub_ne_zero.mpr h⟩
    simp only [dot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show φ i * x i * (ψ j * y j) = φ i * ψ j * (x i * y j) by ring, hxy i j]; ring

namespace RegularPairedData

variable (P : RegularPairedData F)

/-- On a side with common factor `a`, the side form on covectors annihilating `a` factors
through `X`. -/
theorem side_root [CharP F 2] [IsAlgClosed F] (s : RegularSide F) (hα : s.α = P.α)
    {a : Vec 4 F} (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}) :
    ∃ γ : Vec 4 F → Vec 4 F, ∀ φ ψ : Vec 4 F, dot φ a = 0 → dot ψ a = 0 → ∀ v : Vec 6 F,
      bil (s.A v) φ ψ = bil (P.X v) (γ φ) (γ ψ) := by
  have hg : ∀ φ : Vec 4 F, ∀ v : Vec 6 F,
      ∑ t, (dot φ (s.x t) * dot φ (s.y t)) * dot (P.α t) v = 0 := by
    intro φ v
    rw [← bil_alt_self (s.alt v) φ, s.bil_A, hα]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  choose c hc using fun φ => P.exists_w_coeff _ (hg φ)
  refine ⟨fun φ => vecSqrt (c φ), fun φ ψ hφ hψ v => ?_⟩
  have hsq : ∀ φ t, dot φ (s.x t) * dot φ (s.y t) = dot (vecSqrt (c φ)) (P.r t) ^ 2 := by
    intro φ t
    rw [hc φ t, dot_vecSqrt_sq, dot]
    exact Finset.sum_congr rfl fun k _ => by rw [P.r_sq]
  have hpt : ∀ t, dot φ (s.x t) * dot ψ (s.y t) =
      dot (vecSqrt (c φ)) (P.r t) * dot (vecSqrt (c ψ)) (P.r t) := by
    intro t
    apply eq_of_sq_eq_sq_char_two
    have hsym := commonFactor_symm ha (hcf t) hφ hψ
    calc (dot φ (s.x t) * dot ψ (s.y t)) ^ 2
        = (dot φ (s.x t) * dot φ (s.y t)) * (dot ψ (s.x t) * dot ψ (s.y t)) := by
          rw [pow_two]; nth_rewrite 2 [hsym]; ring
      _ = _ := by rw [hsq φ t, hsq ψ t]; ring
  rw [s.bil_A, P.bil_X, hα]
  exact Finset.sum_congr rfl fun t _ => by rw [hpt t]

end RegularPairedData

end OctonionRank
