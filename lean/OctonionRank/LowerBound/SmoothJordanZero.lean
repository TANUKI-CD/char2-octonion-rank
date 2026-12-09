import OctonionRank.LowerBound.SmoothJordanSplit

/-! The Jordan twist when `(D u)₀₀ = d₀₀ u₀₀` (this covers the unit multiplier `σ = 1`). Then
every node with `z ≠ d₀₀` has `u₀₀ = 0`, so it has a zero first row or a zero first column; by
graph distinctness there are at most two of them. The spread lemma puts the image of `W`, of
rank three, in their span. -/

namespace OctonionRank

open Module Matrix Finset

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- Three independent matrices of the form `!![0, *; *, *]`. -/
theorem jordan_W_indep (σ : F) (hσ : σ ≠ 0) :
    LinearIndependent F ![(!![0, σ; 0, 0] : Matrix (Fin 2) (Fin 2) F), !![0, σ; σ, σ],
      !![0, σ; σ, 0]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e01 := congrFun (congrFun hg 0) 1
  have e10 := congrFun (congrFun hg 1) 0
  have e11 := congrFun (congrFun hg 1) 1
  simp [Fin.sum_univ_three] at e01 e10 e11
  have g1 : g 1 = 0 := e11.resolve_right hσ
  have g2 : g 2 = 0 := by
    rw [g1, zero_mul, zero_add] at e10
    exact (mul_eq_zero.mp e10).resolve_right hσ
  have g0 : g 0 = 0 := by
    rw [g1, g2] at e01; simpa [hσ] using e01
  intro i; fin_cases i <;> assumption

/-- The case `(D e₀₁)₀₀ = (D e₁₀)₀₀ = (D e₁₁)₀₀ = 0` is impossible. -/
theorem jordan_false_00 [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) (h01 : K.D (e2 0 1) 0 0 = 0) (h10 : K.D (e2 1 0) 0 0 = 0)
    (h11 : K.D (e2 1 1) 0 0 = 0) : False := by
  classical
  set d := K.D (e2 0 0) 0 0 with hd
  set z : Fin 10 → F := fun t => K.r' t + σ * K.r t with hzdef
  have hz : ∀ t, (z t + d) * K.N.u t 0 0 = 0 := by
    intro t
    have n00 := (K.jordan_node_apply hG σ hH t).1
    have E := K.D_entry (K.N.u t) 0 0
    rw [h01, h10, h11, ← hd] at E
    simp only [hzdef]
    linear_combination (norm := char2_ring) n00 - E
  set T := univ.filter fun t => z t + d ≠ 0
  have hT0 : ∀ t ∈ T, K.N.u t 0 0 = 0 := fun t ht =>
    (mul_eq_zero.mp (hz t)).resolve_left (mem_filter.mp ht).2
  have hT1 : (T.filter fun t => K.N.u t 0 1 = 0).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have hrow : ∀ c ∈ T.filter (fun t => K.N.u t 0 1 = 0),
        Matrix.vecMul ![1, 0] (K.N.u c) = 0 := by
      intro c hc
      obtain ⟨hcT, hc1⟩ := mem_filter.mp hc
      funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, hT0 c hcT, hc1]
    exact K.N.left_ker_unique ![1, 0] (by intro h; simpa using congrFun h 0) (hrow a ha)
      (hrow b hb)
  have hT2 : (T.filter fun t => ¬ K.N.u t 0 1 = 0).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have hcol : ∀ c ∈ T.filter (fun t => ¬ K.N.u t 0 1 = 0),
        (K.N.u c).mulVec ![1, 0] = 0 := by
      intro c hc
      obtain ⟨hcT, hc1⟩ := mem_filter.mp hc
      have hd := K.N.det_zero c
      rw [Matrix.det_fin_two, hT0 c hcT, zero_mul, zero_sub, neg_eq_zero] at hd
      have h10' := (mul_eq_zero.mp hd).resolve_left hc1
      funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, hT0 c hcT, h10']
    exact K.N.right_ker_unique ![1, 0] (by intro h; simpa using congrFun h 0) (hcol a ha)
      (hcol b hb)
  have hTc : T.card ≤ 2 := by
    have := card_filter_add_card_filter_not (s := T) (fun t => K.N.u t 0 1 = 0)
    omega
  set V := Submodule.span F ((T.image K.N.u : Finset _) : Set (Matrix (Fin 2) (Fin 2) F))
  have hV : finrank F V ≤ 2 :=
    (finrank_span_finset_le_card (R := F) (T.image K.N.u)).trans (card_image_le.trans hTc)
  have hmem : ∀ X : Matrix (Fin 2) (Fin 2) F,
      !![0, σ * (X 0 0 + X 0 1 + X 1 0); σ * (X 0 1 + X 1 0), σ * X 0 1] ∈ V := by
    intro X
    obtain ⟨c, hc⟩ := K.spread_W hG σ d X
    rw [hH, jordan_W] at hc
    rw [hc]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht : t ∈ T
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (mem_image_of_mem _ ht)))
    · have : K.r' t + σ * K.r t + d = 0 := by
        simpa [T, hzdef] using ht
      rw [this, mul_zero, zero_smul]; exact Submodule.zero_mem _
  have hle : Submodule.span F (Set.range ![(!![0, σ; 0, 0] : Matrix (Fin 2) (Fin 2) F),
      !![0, σ; σ, σ], !![0, σ; σ, 0]]) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [e2] using hmem (e2 0 0)
    · simpa [e2] using hmem (e2 0 1)
    · simpa [e2] using hmem (e2 1 0)
  have h3 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (jordan_W_indep σ hσ), Fintype.card_fin] at h3
  omega

end SmoothPairCore

end OctonionRank
