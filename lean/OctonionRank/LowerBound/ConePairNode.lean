import OctonionRank.LowerBound.ConePairTransfer

/-! Entries of a dyad of a cone side at a node in a ruling chart. If the polar part has cone
coordinates `κ (a, ξ, 1, ξ²)`, then the dyad has the form
`κ (S e eᵀ + r e fᵀ + (r + 1) f eᵀ + T f fᵀ)` with `e = (1, ξ, 0, 0)`, `f = (0, a, ξ, 1)`; we only
record the entry relations used later. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

/-- Coordinates of the two factors of a dyad whose polar part is a chart point of the cone. -/
theorem dyad_chart_factors [CharP F 2] (u v : Fin 4 → F) {κ ξ a : F} (hκ : κ ≠ 0)
    (h01 : u 0 * v 1 + u 1 * v 0 = κ * a) (h02 : u 0 * v 2 + u 2 * v 0 = κ * ξ)
    (h03 : u 0 * v 3 + u 3 * v 0 = κ) (h13 : u 1 * v 3 + u 3 * v 1 = κ * ξ)
    (h23 : u 2 * v 3 + u 3 * v 2 = 0) :
    v 2 = ξ * v 3 ∧ u 2 = ξ * u 3 ∧ u 1 = ξ * u 0 + a * u 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have : (v 2 + ξ * v 3) * κ = 0 := by
      linear_combination (norm := char2_ring) v 3 * h02 + v 2 * h03 + v 0 * h23
    have := (mul_eq_zero.mp this).resolve_right hκ
    linear_combination (norm := char2_ring) this
  · have : (u 2 + ξ * u 3) * κ = 0 := by
      linear_combination (norm := char2_ring) u 3 * h02 + u 2 * h03 + u 0 * h23
    have := (mul_eq_zero.mp this).resolve_right hκ
    linear_combination (norm := char2_ring) this
  · have : (u 1 + ξ * u 0 + a * u 3) * κ = 0 := by
      linear_combination (norm := char2_ring) u 3 * h01 + u 1 * h03 + u 0 * h13
    have := (mul_eq_zero.mp this).resolve_right hκ
    linear_combination (norm := char2_ring) this

namespace RegularSide

variable {s : RegularSide F}

/-- The entry relations of a dyad of a cone side at a chart node. -/
theorem ConeSide.node_entries [CharP F 2] (h : s.ConeSide) (t : Fin 10)
    (hc : h.nodes.w t 2 ≠ 0) :
    let N := h.nodes
    let D := s.dyad t
    D 0 2 = N.nx t * D 0 3 ∧ D 1 2 = N.nx t * D 1 3 ∧
      D 1 3 = N.nx t * D 0 3 + N.na t * D 3 3 ∧ D 2 3 = N.nx t * D 3 3 ∧
      D 0 0 * D 3 3 = D 0 3 * (D 0 3 + N.w t 2) ∧
      D 0 0 = N.w t 2 * (N.na t * N.α 0 + (N.fp 0).eval (N.nx t)) ∧
      D 3 3 = N.w t 2 * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) := by
  intro N D
  have hp := N.node_point t hc
  have hw : N.w t = coneCoords (polarPart (s.dyad t)) := rfl
  have w0 : N.w t 0 = s.x t 0 * s.y t 1 + s.x t 1 * s.y t 0 := rfl
  have w1 : N.w t 1 = s.x t 0 * s.y t 2 + s.x t 2 * s.y t 0 := rfl
  have w2 : N.w t 2 = s.x t 0 * s.y t 3 + s.x t 3 * s.y t 0 := rfl
  have e0 : N.w t 0 = N.w t 2 * N.na t := by have := congrFun hp 0; simpa using this
  have e1 : N.w t 1 = N.w t 2 * N.nx t := by have := congrFun hp 1; simpa using this
  have h23 := (h.cone t).1; have hb := (h.cone t).2
  simp only [polarPart_apply, RegularSide.dyad] at h23 hb
  obtain ⟨hv, hu, hu1⟩ := dyad_chart_factors (s.x t) (s.y t) hc
    (by rw [← w0, e0]) (by rw [← w1, e1]) w2.symm (by rw [← hb, ← w1, e1]) h23
  have hL := h.exists_L.choose_spec t
  have hLw : N.L (N.w t) = h.exists_L.choose (coneCoords (polarPart (s.dyad t))) := rfl
  have hpt : ∀ j, N.L (N.w t) j = N.w t 2 * (N.na t * N.α j + (N.fp j).eval (N.nx t)) := by
    have hLs : N.L (N.w t) = N.w t 2 • N.L ![N.na t, N.nx t, 1, N.nx t ^ 2] := by
      rw [← map_smul, ← hp]
    intro j
    rw [hLs, Pi.smul_apply, smul_eq_mul, N.L_point]
  have d0 := hpt 0; have d3 := hpt 3
  rw [hLw, hL] at d0 d3
  simp only [diag4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at d0 d3
  simp only [D, RegularSide.dyad] at d0 d3 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, d0, d3⟩
  · rw [hv]; ring
  · rw [hv]; ring
  · rw [hu1]; ring
  · rw [hu]; ring
  · rw [w2]; char2_ring

end RegularSide

end OctonionRank
