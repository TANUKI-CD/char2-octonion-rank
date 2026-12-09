import OctonionRank.LowerBound.PairedQuadricSmoothQuad
import OctonionRank.LowerBound.PairedQuadricConeChart
import OctonionRank.LowerBound.PairedQuadricSmoothCF

/-! A smooth side cannot be paired with a cone side: the ten nodes lie on a unique quadric
(the Segre quadric of the smooth side), whereas the cone side puts them on the two independent
quadrics `b² + cd` and `cL₂ + dL₃`. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Uniqueness of the quadric through the nodes, without a chart. -/
theorem unique22_nodes [CharP F 2] [IsAlgClosed F]
    (Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (h : ∀ t, Bq (N.u t) (N.u t) = 0) : ∃ ρ : F, ∀ u, Bq u u = ρ * u.det := by
  obtain ⟨A, B, hA, hB, hc⟩ := N.exists_chart
  set N' := N.transform A B hA hB
  let T := blockLin A⁻¹ B⁻¹
  have hu : ∀ t, T (N'.u t) = N.u t := fun t => block_cancel hA hB (N.u t)
  obtain ⟨ρ, hρ⟩ := N'.unique22 hc ((Bq.comp T).compl₂ T) (fun t => by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, hu]; exact h t)
  refine ⟨ρ * (A.det * B.det), fun u => ?_⟩
  have := hρ (A * u * Bᵀ)
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, T, blockLin, LinearMap.coe_mk,
    AddHom.coe_mk, block_cancel hA hB] at this
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- The nodes span all `2 × 2` matrices. -/
theorem span_nodes : Submodule.span F (Set.range N.u) = ⊤ := by
  classical
  have h410 : 4 ≤ 10 := by norm_num
  set f : Fin 4 → Matrix (Fin 2) (Fin 2) F := fun i => N.u (Fin.castLE h410 i) with hf
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let S : Finset (Fin 10) := Finset.univ.image (Fin.castLE h410)
    let c : Fin 10 → F := fun t => if h : t.val < 4 then g ⟨t.val, h⟩ else 0
    have hS : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
    have hsum : ∑ t ∈ S, c t • N.u t = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective _ h)]
      simpa [c, hf] using hg
    have := N.indep S hS c hsum (Fin.castLE h410 i) (Finset.mem_image_of_mem _ (by simp))
    simpa [c] using this
  have h4 : Fintype.card (Fin 4) = finrank F (Submodule.span F (Set.range f)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Fintype.card_fin] at h4
  have hle : Submodule.span F (Set.range f) ≤ Submodule.span F (Set.range N.u) := by
    apply Submodule.span_mono; rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have h5 := Submodule.finrank_mono hle
  have hM : finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by rw [Module.finrank_matrix]; simp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [hM]; omega

end SmoothNodes

/-- A quadratic form `c L₂ + d L₃` vanishing identically forces the degenerate shape. -/
theorem cone_quad_zero_degenerate [CharP F 2] (L : (Fin 4 → F) →ₗ[F] (Fin 4 → F))
    (h : ∀ w : Fin 4 → F, w 2 * L w 2 + w 3 * L w 3 = 0) :
    ∃ lam : F, ∀ u : Fin 4 → F, L u 2 = lam * u 3 ∧ L u 3 = lam * u 2 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin 4 → Fin 4 → F, ∀ w j, L w j =
      w 0 * ℓ 0 j + w 1 * ℓ 1 j + w 2 * ℓ 2 j + w 3 * ℓ 3 j := by
    refine ⟨fun i j => L (Pi.single i 1) j, fun w j => ?_⟩
    conv_lhs => rw [show w = w 0 • (Pi.single 0 1 : Fin 4 → F) + w 1 • Pi.single 1 1 +
      w 2 • Pi.single 2 1 + w 3 • Pi.single 3 1 by funext i; fin_cases i <;> simp [Pi.single_apply]]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have k : ∀ a b c d : F, c * (a * ℓ 0 2 + b * ℓ 1 2 + c * ℓ 2 2 + d * ℓ 3 2) +
      d * (a * ℓ 0 3 + b * ℓ 1 3 + c * ℓ 2 3 + d * ℓ 3 3) = 0 := by
    intro a b c d
    have := h ![a, b, c, d]
    rw [hℓ, hℓ] at this
    simpa using this
  have z22 := k 0 0 1 0; have z33 := k 0 0 0 1
  simp at z22 z33
  have z02 := k 1 0 1 0; have z03 := k 1 0 0 1; have z12 := k 0 1 1 0; have z13 := k 0 1 0 1
  have z23 := k 0 0 1 1
  simp [z22, z33] at z02 z03 z12 z13 z23
  refine ⟨ℓ 3 2, fun u => ⟨?_, ?_⟩⟩
  · rw [hℓ]; simp [z02, z12, z22]; ring
  · rw [hℓ]; simp [z03, z13, z33]; linear_combination (norm := char2_ring) u 2 * z23

namespace RegularSide

/-- A smooth side cannot be paired with a cone side. -/
theorem smooth_cone_pair_false [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (h₂ : s₂.ConeSide) : False := by
  set N := h₁.nodes
  set C₂ := h₂.nodes
  obtain ⟨Pp, hPp⟩ := s₁.factor_cross s₂ hp.1 h₁.ind h₁.four polarPart
    (fun M hM => polarPart_alt hM)
  let coneLin : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 4 → F) :=
    { toFun := coneCoords
      map_add' := fun M M' => by funext i; fin_cases i <;> rfl
      map_smul' := fun c M => by funext i; fin_cases i <;> rfl }
  let W : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 4 → F) := coneLin ∘ₗ Pp ∘ₗ embedSmooth
  have hu : ∀ t, embedSmooth (N.u t) = polarPart (s₁.dyad t) := fun t =>
    embedSmooth_blockU (polar_isAlt s₁ t) (h₁.smooth t)
  have hW : ∀ t, W (N.u t) = C₂.w t := by
    intro t
    simp only [W, LinearMap.comp_apply, hu, ← hPp]
    rfl
  let L := C₂.L
  let B₁ : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => W u 1 * W v 1 + W u 2 * W v 3)
      (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)
  let B₂ : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => W u 2 * L (W v) 2 + W u 3 * L (W v) 3)
      (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)
  obtain ⟨ρ₁, hρ₁⟩ := N.unique22_nodes B₁ (fun t => by
    simp only [B₁, LinearMap.mk₂_apply, hW]
    have := C₂.pf t
    linear_combination (norm := char2_ring) this)
  obtain ⟨ρ₂, hρ₂⟩ := N.unique22_nodes B₂ (fun t => by
    simp only [B₂, LinearMap.mk₂_apply, hW]
    exact C₂.N1 t)
  -- `W` is injective, hence onto
  have hWinj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu0
    have hspan := N.span_nodes
    have hmem : u ∈ Submodule.span F (Set.range N.u) := by rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    have hW0 : coneCoords (polarPart (s₂.combSig c)) = 0 := by
      rw [← hu0]
      simp only [map_sum, map_smul, hW]
      simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      funext i
      simp only [coneCoords, Finset.sum_apply, Pi.smul_apply]
      have hCw : ∀ t, C₂.w t = coneCoords (polarPart (s₂.dyad t)) := fun t => rfl
      fin_cases i <;> simp [hCw, coneCoords, Matrix.sum_apply]
    have hpalt : IsAltMatrix (polarPart (s₂.combSig c)) := by
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · rw [polarPart_apply, CharTwo.add_self_eq_zero]
      · rw [polarPart_apply, polarPart_apply, add_comm]
    have hpcone : ConePolar (polarPart (s₂.combSig c)) := by
      simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, (h₂.cone _).1, mul_zero,
          Finset.sum_const_zero]
      · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, (h₂.cone _).2]
    have hp0 : polarPart (s₂.combSig c) = 0 := by
      rw [← embedCone_coneCoords hpalt hpcone, hW0, map_zero]
    have halt₂ := s₂.alt_of_polar_zero_four h₂.ind h₂.four (s₂.combSig_mem_dyadSpan c) hp0
    obtain ⟨v, hv⟩ := s₂.exists_coef_of_alt h₂.ind c halt₂
    have h1 : s₁.combSig c = s₁.A v := by
      rw [s₁.A_eq_sum]
      simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, ← hp.1, hv]
    have hp1 : polarPart (s₁.combSig c) = 0 := by rw [h1]; exact polarPart_alt (s₁.alt v)
    have := congrArg blockU hp1
    simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] at this
    rw [show (0 : Matrix (Fin 2) (Fin 2) F) = blockU 0 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    rw [← this]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hNu : ∀ t, N.u t = blockU (polarPart (s₁.dyad t)) := fun t => rfl
    fin_cases i <;> fin_cases j <;> simp [hNu, blockU, Matrix.sum_apply]
  have hdim : finrank F (Matrix (Fin 2) (Fin 2) F) = finrank F (Fin 4 → F) := by
    rw [Module.finrank_matrix]; simp
  have hWsurj : Function.Surjective W :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hWinj
  obtain ⟨u₁, hu₁⟩ := hWsurj (Pi.single 1 1)
  have e1 := hρ₁ u₁
  have e2 := hρ₂ u₁
  simp only [B₁, B₂, LinearMap.mk₂_apply, hu₁] at e1 e2
  simp at e1 e2
  have hdet : u₁.det ≠ 0 := by intro h0; rw [h0, mul_zero] at e1; exact one_ne_zero e1
  have hρ₂0 : ρ₂ = 0 := by
    rcases e2 with h | h
    · exact h
    · exact absurd h hdet
  obtain ⟨lam, hlam⟩ := cone_quad_zero_degenerate L (fun w => by
    obtain ⟨u, rfl⟩ := hWsurj w
    have := hρ₂ u
    simp only [B₂, LinearMap.mk₂_apply, hρ₂0, zero_mul] at this
    exact this)
  exact C₂.nondeg lam hlam

end RegularSide

end OctonionRank
