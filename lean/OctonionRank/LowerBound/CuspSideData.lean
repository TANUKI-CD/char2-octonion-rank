import OctonionRank.LowerBound.RegularTenFlatCuspSideForm

/-! Raw cuspidal data of one common-factor side (first step of the cuspidal
coordinate condition).

For a side with factors `x, y` and common factor `a`, a `CuspSideData` is a basis `ξ` of the
covectors annihilating `a`, a covector `χ` with `χ · a = 1`, and cuspidal sections
`gᵢ = cuspPoly κ (e i)`, `ℓᵢ = cuspPoly κ (d i)` with
`(ξᵢ · xₜ)(ξⱼ · yₜ) = lamₜ² gᵢ(τₜ) gⱼ(τₜ)` and
`(ξᵢ · xₜ)(χ · yₜ) + (χ · xₜ)(ξᵢ · yₜ) = lamₜ² ℓᵢ(τₜ)²`.
Such data exist on every side with a common factor, and a change of the basis `ξ` by a
matrix `M` changes `g` by `M` and `ℓ` by an entrywise square root `N` of `M`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- Raw cuspidal data of one side. -/
structure CuspSideData [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P)
    (x y : Fin 10 → Vec 4 F) (a : Vec 4 F) where
  ξ : Fin 3 → Vec 4 F
  χ : Vec 4 F
  indep : LinearIndependent F ξ
  perp : ∀ j, dot (ξ j) a = 0
  unit : dot χ a = 1
  e : Fin 3 → Vec 4 F
  d : Fin 3 → Vec 4 F
  gram : ∀ t i j, dot (ξ i) (x t) * dot (ξ j) (y t) =
    Q.lam t ^ 2 * ((cuspPoly Q.κ (e i)).eval (Q.τ t) * (cuspPoly Q.κ (e j)).eval (Q.τ t))
  polar : ∀ t i, dot (ξ i) (x t) * dot χ (y t) + dot χ (x t) * dot (ξ i) (y t) =
    Q.lam t ^ 2 * ((cuspPoly Q.κ (d i)).eval (Q.τ t)) ^ 2

theorem cuspSide_dot_sum (c : Fin 3 → F) (ξ : Fin 3 → Vec 4 F) (z : Vec 4 F) :
    dot (∑ k, c k • ξ k) z = ∑ k, c k * dot (ξ k) z := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; simp only [mul_assoc]

theorem cuspPoly_sum (κ : F) (c : Fin 3 → F) (e : Fin 3 → Vec 4 F) :
    cuspPoly κ (∑ k, c k • e k) = ∑ k, C (c k) * cuspPoly κ (e k) := by
  simp only [Fin.sum_univ_three, cuspPoly_add, cuspPoly_smul]

theorem cuspSide_bil_symm [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (u v : Vec 4 F) : bil M u v = bil M v u := by
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hM.2 j i]; ring

theorem cuspSide_two [CharP F 2] : (2 : F) = 0 := CharP.cast_eq_zero F 2

/-- Covectors with prescribed values on three independent covectors. -/
theorem cuspSide_exists_dual {ξ : Fin 3 → Vec 4 F} (h : LinearIndependent F ξ) (c : Fin 3 → F) :
    ∃ z : Vec 4 F, ∀ i, dot (ξ i) z = c i := by
  let f : Vec 4 F →ₗ[F] (Fin 3 → F) :=
    { toFun := fun z i => dot (ξ i) z
      map_add' := fun z z' => by funext i; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        funext i; simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  suffices hs : LinearMap.range f = ⊤ by
    obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hs) c
    exact ⟨z, fun i => congrFun hz i⟩
  by_contra hne
  have hlt : finrank F (LinearMap.range f) < 3 := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    rcases hle.lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply hne; apply Submodule.eq_top_of_finrank_eq
      rw [h', Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec _ hlt
  apply hl
  have hzero : ∑ i, l i • ξ i = 0 := by
    funext k
    have := hperp (f (Pi.single k 1)) ⟨_, rfl⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, dot_single_right] at this
    simpa [Finset.sum_apply, dot] using this
  funext i
  exact Fintype.linearIndependent_iff.mp h l hzero i

section

variable [CharP F 2] {P : RegularPairedData F}

/-- The quadratic label function of any covector is relation-orthogonal. -/
theorem cuspSide_diag_rel (s : RegularSide F) (hα : s.α = P.α) (φ : Vec 4 F) (v : Vec 6 F) :
    ∑ t, (dot φ (s.x t) * dot φ (s.y t)) * dot (P.α t) v = 0 := by
  rw [← bil_alt_self (s.alt v) φ, s.bil_A, hα]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The polar label function of two covectors is relation-orthogonal. -/
theorem cuspSide_polar_rel (s : RegularSide F) (hα : s.α = P.α) (φ χ : Vec 4 F) (v : Vec 6 F) :
    ∑ t, (dot φ (s.x t) * dot χ (s.y t) + dot χ (s.x t) * dot φ (s.y t)) * dot (P.α t) v = 0 := by
  have h1 := s.bil_A v φ χ
  have h2 := s.bil_A v χ φ
  rw [cuspSide_bil_symm (s.alt v) χ φ] at h2
  rw [hα] at h1 h2
  have : ∑ t, (dot φ (s.x t) * dot χ (s.y t) + dot χ (s.x t) * dot φ (s.y t)) * dot (P.α t) v =
      bil (s.A v) φ χ + bil (s.A v) φ χ := by
    nth_rewrite 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  linear_combination bil (s.A v) φ χ * cuspSide_two (F := F)

variable [IsAlgClosed F]

/-- Raw cuspidal data exist on every side with a common factor. -/
theorem exists_cuspSideData (Q : CuspFrame P) (s : RegularSide F) (hα : s.α = P.α)
    {a : Vec 4 F} (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}) :
    Nonempty (CuspSideData Q s.x s.y a) := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
  let ξ : Fin 3 → Vec 4 F := fun j => perpVec a i₀ (i₀.succAbove j)
  have hperp : ∀ j, dot (ξ j) a = 0 := fun j => dot_perpVec a i₀ _
  choose e he using fun i => Q.rel_poly _ (cuspSide_diag_rel s hα (ξ i))
  choose d hd using fun i => Q.rel_poly _ (cuspSide_polar_rel s hα (ξ i)
    ((a i₀)⁻¹ • (Pi.single i₀ 1 : Vec 4 F)))
  refine ⟨⟨ξ, (a i₀)⁻¹ • (Pi.single i₀ 1 : Vec 4 F), perpVec_linearIndependent hi₀, hperp, ?_,
    e, d, ?_, fun t i => hd i t⟩⟩
  · simp only [dot, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact inv_mul_cancel₀ hi₀
  · intro t i j
    apply eq_of_sq_eq_sq_char_two
    have hsym := commonFactor_symm ha (hcf t) (hperp i) (hperp j)
    calc (dot (ξ i) (s.x t) * dot (ξ j) (s.y t)) ^ 2
        = (dot (ξ i) (s.x t) * dot (ξ i) (s.y t)) * (dot (ξ j) (s.x t) * dot (ξ j) (s.y t)) := by
          rw [pow_two]; nth_rewrite 2 [hsym]; ring
      _ = _ := by rw [he i t, he j t]; ring

namespace CuspSideData

variable {Q : CuspFrame P} {x y : Fin 10 → Vec 4 F} {a : Vec 4 F}

/-- Change of the basis `ξ` by an invertible matrix `M`; `N` is an entrywise square root. -/
noncomputable def change (S : CuspSideData Q x y a) (M N : Fin 3 → Fin 3 → F)
    (hN : ∀ i k, N i k ^ 2 = M i k) (hM : LinearIndependent F M) : CuspSideData Q x y a where
  ξ i := ∑ k, M i k • S.ξ k
  χ := S.χ
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hk : ∀ k, ∑ i, g i * M i k = 0 := by
      have h0 : ∑ k, (∑ i, g i * M i k) • S.ξ k = 0 := by
        rw [← hg]
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      exact Fintype.linearIndependent_iff.mp S.indep _ h0
    refine Fintype.linearIndependent_iff.mp hM g ?_
    funext k
    simpa [Finset.sum_apply] using hk k
  perp j := by
    rw [cuspSide_dot_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [S.perp k, mul_zero]
  unit := S.unit
  e i := ∑ k, M i k • S.e k
  d i := ∑ k, N i k • S.d k
  gram t i j := by
    rw [cuspSide_dot_sum, cuspSide_dot_sum, cuspPoly_sum, cuspPoly_sum]
    simp only [Fin.sum_univ_three, eval_add, eval_mul, eval_C]
    linear_combination M i 0 * M j 0 * S.gram t 0 0 + M i 0 * M j 1 * S.gram t 0 1 +
      M i 0 * M j 2 * S.gram t 0 2 + M i 1 * M j 0 * S.gram t 1 0 +
      M i 1 * M j 1 * S.gram t 1 1 + M i 1 * M j 2 * S.gram t 1 2 +
      M i 2 * M j 0 * S.gram t 2 0 + M i 2 * M j 1 * S.gram t 2 1 +
      M i 2 * M j 2 * S.gram t 2 2
  polar t i := by
    rw [cuspSide_dot_sum, cuspSide_dot_sum, cuspPoly_sum]
    simp only [Fin.sum_univ_three, eval_add, eval_mul, eval_C]
    rw [← hN i 0, ← hN i 1, ← hN i 2]
    have h2 := cuspSide_two (F := F)
    set l0 := (cuspPoly Q.κ (S.d 0)).eval (Q.τ t)
    set l1 := (cuspPoly Q.κ (S.d 1)).eval (Q.τ t)
    set l2 := (cuspPoly Q.κ (S.d 2)).eval (Q.τ t)
    linear_combination N i 0 ^ 2 * S.polar t 0 + N i 1 ^ 2 * S.polar t 1 +
      N i 2 ^ 2 * S.polar t 2 - Q.lam t ^ 2 * (N i 0 * l0 * (N i 1 * l1) + N i 0 * l0 * (N i 2 * l2) +
        N i 1 * l1 * (N i 2 * l2)) * h2

theorem change_e (S : CuspSideData Q x y a) (M N : Fin 3 → Fin 3 → F)
    (hN : ∀ i k, N i k ^ 2 = M i k) (hM : LinearIndependent F M) (i : Fin 3) :
    (S.change M N hN hM).e i = ∑ k, M i k • S.e k := rfl

theorem change_d (S : CuspSideData Q x y a) (M N : Fin 3 → Fin 3 → F)
    (hN : ∀ i k, N i k ^ 2 = M i k) (hM : LinearIndependent F M) (i : Fin 3) :
    (S.change M N hN hM).d i = ∑ k, N i k • S.d k := rfl

end CuspSideData

end

end OctonionRank
