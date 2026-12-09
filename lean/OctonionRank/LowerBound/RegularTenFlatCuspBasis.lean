import OctonionRank.LowerBound.RegularTenFlatCuspLink

/-! The adapted frame of the terminal argument.  From three independent plus covectors
`ξ₀, ξ₁, ξ₂` and two independent minus covectors `η₀, η₁` with `ξᵢ · ηⱼ = 0` (`i, j < 2`) we
build vectors `v = (η₀, η₁, f₀, f₁)` and covectors `θ = (θ₀, θ₁, ξ₀, ξ₁)` with
`θᵢ · vⱼ = δᵢⱼ` and `ξ₂ · f₀ = ξ₂ · f₁ = 0`.  In this frame Hodge duality acts on the mixed
blocks by swapping both indices (`frame_mixed`). -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Vectors with prescribed pairings against `n` independent covectors. -/
theorem exists_vec_of_values_n {n : ℕ} {ξ : Fin n → Vec 4 F} (h : LinearIndependent F ξ)
    (c : Fin n → F) : ∃ z : Vec 4 F, ∀ i, dot (ξ i) z = c i := by
  let f : Vec 4 F →ₗ[F] (Fin n → F) :=
    { toFun := fun z i => dot (ξ i) z
      map_add' := fun z z' => by funext i; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        funext i; simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  suffices hs : LinearMap.range f = ⊤ by
    obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hs) c
    exact ⟨z, fun i => congrFun hz i⟩
  by_contra hne
  have hlt : finrank F (LinearMap.range f) < n := by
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

/-- An alternating matrix is the combination of its coordinate wedges. -/
theorem alt_eq_wedge_sum [CharP F 2] {A : Matrix (Fin 4) (Fin 4) F} (hA : IsAltMatrix A) :
    A = A 0 1 • wedge (Pi.single 0 1) (Pi.single 1 1) + A 0 2 • wedge (Pi.single 0 1) (Pi.single 2 1)
      + A 0 3 • wedge (Pi.single 0 1) (Pi.single 3 1) + A 1 2 • wedge (Pi.single 1 1) (Pi.single 2 1)
      + A 1 3 • wedge (Pi.single 1 1) (Pi.single 3 1)
      + A 2 3 • wedge (Pi.single 2 1) (Pi.single 3 1) := by
  ext i j
  have d := hA.1
  have s := hA.2
  fin_cases i <;> fin_cases j <;> simp [wedge_apply, Pi.single_apply, d] <;> exact s _ _

theorem bil_add_matrix (M N : Matrix (Fin 4) (Fin 4) F) (u v : Vec 4 F) :
    bil (M + N) u v = bil M u v + bil N u v := by
  simp only [bil, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem hodgeAlt_add (M N : Matrix (Fin 4) (Fin 4) F) :
    hodgeAlt (M + N) = hodgeAlt M + hodgeAlt N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeAlt]

theorem hodgeAlt_smul (c : F) (M : Matrix (Fin 4) (Fin 4) F) :
    hodgeAlt (c • M) = c • hodgeAlt M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeAlt]

/-- The adapted frame. -/
structure CuspBasis (ξ : Fin 3 → Vec 4 F) (η₀ η₁ : Vec 4 F) where
  v : Fin 4 → Vec 4 F
  θ : Fin 4 → Vec 4 F
  v0 : v 0 = η₀
  v1 : v 1 = η₁
  θ2 : θ 2 = ξ 0
  θ3 : θ 3 = ξ 1
  dual : ∀ i j, dot (θ i) (v j) = if i = j then 1 else 0
  ξ2f0 : dot (ξ 2) (v 2) = 0
  ξ2f1 : dot (ξ 2) (v 3) = 0

namespace CuspBasis

variable {ξ : Fin 3 → Vec 4 F} {η₀ η₁ : Vec 4 F} (B : CuspBasis ξ η₀ η₁)

theorem v_linearIndependent : LinearIndependent F B.v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (dot (B.θ i)) hc
  rw [dot_sum_smul] at this
  simp only [B.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at this
  simpa [dot] using this

/-- Expansion of a vector in the frame. -/
theorem expand (u : Vec 4 F) : u = ∑ k, dot (B.θ k) u • B.v k := by
  -- the difference is killed by all `θ`, hence by a basis of covectors
  set d := u - ∑ k, dot (B.θ k) u • B.v k with hd
  have hθd : ∀ i, dot (B.θ i) d = 0 := by
    intro i
    rw [hd]
    have : dot (B.θ i) (u - ∑ k, dot (B.θ k) u • B.v k) =
        dot (B.θ i) u - ∑ k, dot (B.θ k) u * dot (B.θ i) (B.v k) := by
      rw [← dot_sum_smul]; simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    simp [B.dual]
  -- θ independent
  have hθ : LinearIndependent F B.θ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun z => dot z (B.v i)) hc
    have e : dot (∑ k, c k • B.θ k) (B.v i) = ∑ k, c k * dot (B.θ k) (B.v i) := by
      rw [dot_comm', dot_sum_smul]; simp only [dot_comm']
    rw [e] at this
    simp only [B.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    simpa [dot] using this
  have hd0 : d = 0 := by
    funext j
    -- use that the θ span all covectors: write `eⱼ = ∑ cₖ θₖ`
    let b := basisOfLinearIndependentOfCardEqFinrank hθ
      (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    have hj : (Pi.single j 1 : Vec 4 F) = ∑ k, b.repr (Pi.single j 1) k • B.θ k := by
      conv_lhs => rw [← b.sum_repr (Pi.single j 1)]
      simp [b]
    have : dot (Pi.single j 1) d = 0 := by
      rw [hj, dot_comm', dot_sum_smul]
      apply Finset.sum_eq_zero; intro k _
      rw [dot_comm', hθd k, mul_zero]
    rw [dot_comm', dot_single_right] at this
    simpa using this
  rw [hd] at hd0
  exact (sub_eq_zero.mp hd0)

end CuspBasis

end OctonionRank
