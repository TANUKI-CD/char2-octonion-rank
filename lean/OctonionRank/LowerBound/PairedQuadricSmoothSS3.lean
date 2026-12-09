import OctonionRank.LowerBound.PairedQuadricSmoothSS2

/-! The semisimple nonunit case: the split equations through the nodes are multiples of
explicit contractions of `D`, and the rank-one relations of the dyads give, at every node in
either chart, a fixed quadratic relation between `r' + r t` (resp. `r' + r t'`) and `r`. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

theorem ss_node_relations [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (ht : t ≠ 0) :
    ∃ ab : F, ∀ s,
      (t' * (K.r' s + K.r s * t) + (t * K.D (e2 1 0) 0 1 + t' * K.D (e2 1 0) 1 0)) *
          (K.r' s + K.r s * t + (K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0)) * K.N.u s 0 0 ^ 2 =
        ab * (K.r s ^ 2 + K.r s) * K.N.u s 0 0 ^ 2 ∧
      (t * (K.r' s + K.r s * t') + (t * K.D (e2 0 1) 0 1 + t' * K.D (e2 0 1) 1 0)) *
          (K.r' s + K.r s * t' + (K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0)) * K.N.u s 1 1 ^ 2 =
        ab * (K.r s ^ 2 + K.r s) * K.N.u s 1 1 ^ 2 := by
  obtain ⟨a01, a10, b01, b10⟩ := K.ss_mixed_rows hG t t' σ hH hσ hσ0 hσ1 ht
  set d11 := K.D (e2 0 1) 0 1
  set d12 := K.D (e2 1 0) 0 1
  set d21 := K.D (e2 0 1) 1 0
  set d22 := K.D (e2 1 0) 1 0
  set c1 := t * d12 + t' * d22 with hc1
  set c1' := t * d11 + t' * d21 with hc1'
  set c2 := d11 + d21 with hc2
  set c2' := d12 + d22 with hc2'
  -- eigen entries at a node
  have hent : ∀ s, K.D (K.N.u s) 0 0 = (K.r' s + K.r s * t) * K.N.u s 0 0 ∧
      K.D (K.N.u s) 1 1 = (K.r' s + K.r s * t') * K.N.u s 1 1 ∧
      K.N.u s 0 1 * d11 + K.N.u s 1 0 * d12 = K.r' s * K.N.u s 0 1 + K.r s * t' * K.N.u s 1 0 ∧
      K.N.u s 0 1 * d21 + K.N.u s 1 0 * d22 = K.r' s * K.N.u s 1 0 + K.r s * t * K.N.u s 0 1 := by
    intro s
    have he := K.eigen' hG s
    have g00 := congrFun (congrFun he 0) 0
    have g11 := congrFun (congrFun he 1) 1
    have g01 := congrFun (congrFun he 0) 1
    have g10 := congrFun (congrFun he 1) 0
    rw [hH] at g00 g11 g01 g10
    rw [K.D_apply_entries] at g01 g10
    simp [Matrix.mul_apply, Fin.sum_univ_two, a01, a10, b01, b10] at g00 g11 g01 g10
    refine ⟨by linear_combination g00, by linear_combination g11, by linear_combination g01,
      by linear_combination g10⟩
  let L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) :=
    { toFun := fun u => ![t' * K.D u 0 0 + c1 * u 0 0, t * K.D u 1 1 + c1' * u 1 1]
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a u => by funext i; fin_cases i <;> simp <;> ring }
  let M : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) :=
    { toFun := fun u => ![K.D u 0 0 + c2 * u 0 0, K.D u 1 1 + c2' * u 1 1]
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a u => by funext i; fin_cases i <;> simp <;> ring }
  have hL : ∀ s (v : Fin 2 → F), Matrix.vecMul v (K.N.u s) = 0 →
      v 0 ^ 2 * L (K.N.u s) 0 + v 1 ^ 2 * L (K.N.u s) 1 = 0 := by
    intro s v hv
    obtain ⟨e00, e11, E01, E10⟩ := hent s
    have hv0 := congrFun hv 0
    have hv1 := congrFun hv 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hv0 hv1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [e00, e11]
    linear_combination (norm := char2_ring) v 0 * v 1 * t * E01 + v 0 * v 1 * t' * E10 +
      (v 0 * c1 + v 0 * (K.r' s * t' + K.r s * t * t')) * hv0 +
      (v 1 * c1' + v 1 * (K.r' s * t + K.r s * t * t')) * hv1 +
      v 0 * v 1 * K.N.u s 0 1 * hc1' + v 0 * v 1 * K.N.u s 1 0 * hc1
  have hM : ∀ s (w : Fin 2 → F), (K.N.u s).mulVec w = 0 →
      w 0 ^ 2 * M (K.N.u s) 0 + w 1 ^ 2 * M (K.N.u s) 1 = 0 := by
    intro s w hw
    obtain ⟨e00, e11, E01, E10⟩ := hent s
    have hw0 := congrFun hw 0
    have hw1 := congrFun hw 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw0 hw1
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [e00, e11]
    linear_combination (norm := char2_ring) w 0 * w 1 * E01 + w 0 * w 1 * E10 +
      (w 0 * c2 + w 0 * (K.r' s + K.r s * t)) * hw0 +
      (w 1 * c2' + w 1 * (K.r' s + K.r s * t')) * hw1 +
      w 0 * w 1 * K.N.u s 0 1 * hc2 + w 0 * w 1 * K.N.u s 1 0 * hc2'
  obtain ⟨α, hα⟩ := K.N.unique31_nodes L hL
  obtain ⟨β, hβ⟩ := K.N.unique13_nodes M hM
  refine ⟨α * β, fun s => ?_⟩
  obtain ⟨e00, e11, -, -⟩ := hent s
  have hL0 := congrFun (LinearMap.congr_fun hα (K.N.u s)) 0
  have hL1 := congrFun (LinearMap.congr_fun hα (K.N.u s)) 1
  have hM0 := congrFun (LinearMap.congr_fun hβ (K.N.u s)) 0
  have hM1 := congrFun (LinearMap.congr_fun hβ (K.N.u s)) 1
  simp only [L, M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hL0 hL1 hM0 hM1
  rw [e00] at hL0 hM0
  rw [e11] at hL1 hM1
  have r00 := K.rk1 s 0 0
  have r11 := K.rk1 s 1 1
  constructor
  · linear_combination (t' * (K.r' s + K.r s * t) + c1) * K.N.u s 0 0 * hM0 +
      β * K.N.LQ (K.N.u s) 0 * hL0 + α * β * r00
  · linear_combination (t * (K.r' s + K.r s * t') + c1') * K.N.u s 1 1 * hM1 +
      β * K.N.LQ (K.N.u s) 1 * hL1 + α * β * r11

end SmoothPairCore

end OctonionRank
