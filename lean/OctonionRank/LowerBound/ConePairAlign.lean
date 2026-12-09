import OctonionRank.LowerBound.ConePairPencil

/-! Alignment of two paired cone sides. The cone coordinates of the second side are a linear
image `Pm` of those of the first. The pulled-back cone `b² + cd ∘ Pm` lies in the pencil of the
first side; its vertex `Pm⁻¹ e₀` lies on every quadric through the first nodes (vertex lemma for
the second side), which forces the pencil coefficient of the splitting quadric to vanish.
Hence `Pm` is a similitude of the cone, and every similitude of the cone is induced by a
cone-preserving congruence (`coneZ`), constructed with square roots in characteristic two. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

/-- The Pfaffian quadric in cone coordinates. -/
def conePf (w : Fin 4 → F) : F := w 1 ^ 2 + w 2 * w 3

/-- A bilinear form whose diagonal is the cone quadric. -/
def pfBil : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v => u 1 * v 1 + u 2 * v 3)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem pfBil_apply (u v : Fin 4 → F) : pfBil u v = u 1 * v 1 + u 2 * v 3 := rfl

theorem pfBil_self (w : Fin 4 → F) : pfBil w w = conePf w := by
  rw [pfBil_apply, conePf]; ring

theorem eq_of_sq_eq_sq_charTwo [CharP F 2] {a b : F} (h : a ^ 2 = b ^ 2) : a = b := by
  have : (a + b) ^ 2 = 0 := by linear_combination (norm := char2_ring) h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linear_combination (norm := char2_ring) this

namespace ConeNodes

variable (N : ConeNodes F)

/-- A bilinear form whose diagonal is the first splitting quadric `c L₂ + d L₃`. -/
def n1Bil : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v => u 2 * N.L v 2 + u 3 * N.L v 3)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem n1Bil_apply (u v : Fin 4 → F) : N.n1Bil u v = u 2 * N.L v 2 + u 3 * N.L v 3 := rfl

theorem conePf_w [CharP F 2] (t : Fin 10) : conePf (N.w t) = 0 := by
  rw [conePf]; linear_combination (norm := char2_ring) N.pf t

/-- The cone coordinates of the second side are a similitude image of those of the first. -/
theorem similitude [CharP F 2] [IsAlgClosed F] (N₂ : ConeNodes F) (hα3 : N.α 3 ≠ 0)
    (hc : ∀ t, N.w t 2 ≠ 0) (hinj : Function.Injective N.nx)
    (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (Pm : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) (hPm : ∀ t, N₂.w t = Pm (N.w t)) :
    ∃ l : F, l ≠ 0 ∧ ∀ w, conePf (Pm w) = l * conePf w := by
  classical
  -- the pulled-back cone lies in the pencil of the first side
  obtain ⟨l, m, hlm⟩ := N.pencil_of_chart hα3 hc hinj hAB (pfBil.compl₁₂ Pm.toLinearMap Pm.toLinearMap)
    (fun t => by
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, pfBil_self, ← hPm]
      exact N₂.conePf_w t)
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, pfBil_self] at hlm
  -- the vertex of the pulled-back cone
  have hv1 : conePf (Pm.symm (Pi.single 0 1)) = 0 := by
    have := N₂.vertex_of_nodes (pfBil.compl₁₂ Pm.symm.toLinearMap Pm.symm.toLinearMap) (fun t => by
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, pfBil_self, hPm,
        LinearEquiv.symm_apply_apply]
      exact N.conePf_w t)
    simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, pfBil_self] using this
  have hv2 : N.n1Bil (Pm.symm (Pi.single 0 1)) (Pm.symm (Pi.single 0 1)) = 0 := by
    have := N₂.vertex_of_nodes (N.n1Bil.compl₁₂ Pm.symm.toLinearMap Pm.symm.toLinearMap)
      (fun t => by
        simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hPm, LinearEquiv.symm_apply_apply,
          n1Bil_apply]
        exact N.N1 t)
    simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] using this
  rw [n1Bil_apply] at hv2
  have hshift : ∀ w, conePf (Pm (Pm.symm (Pi.single 0 1) + w)) = conePf (Pm w) := by
    intro w
    rw [map_add, LinearEquiv.apply_symm_apply]
    simp [conePf]
  generalize hv : Pm.symm (Pi.single 0 1) = v at hv1 hv2 hshift
  have hL : ∀ u j, N.L u j = u 0 * N.α j + u 1 * N.L (Pi.single 1 1) j +
      u 2 * N.L (Pi.single 2 1) j + u 3 * N.L (Pi.single 3 1) j := by
    intro u j
    conv_lhs => rw [vec4_decomp u]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
  -- the key identity in the direction `w`
  have key : ∀ w, m * (v 2 * N.L w 2 + w 2 * N.L v 2 + v 3 * N.L w 3 + w 3 * N.L v 3) +
      l * (v 2 * w 3 + v 3 * w 2) = 0 := by
    intro w
    have h1 := hshift w
    rw [hlm, hlm] at h1
    have hLv : ∀ j, N.L (v + w) j = N.L v j + N.L w j := fun j => by rw [map_add]; rfl
    simp only [conePf, Pi.add_apply, hLv] at h1 hv1
    linear_combination (norm := char2_ring) h1 + l * hv1 + m * hv2
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨z, hz', hz⟩ := N.exists_A_root hα3
    have k0 := key ![1, 0, 0, 0]
    rw [hL ![1, 0, 0, 0] 2, hL ![1, 0, 0, 0] 3] at k0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, mul_zero,
      add_zero] at k0
    have h23 : N.α 2 * v 2 + N.α 3 * v 3 = 0 :=
      (mul_eq_zero.mp (show m * (N.α 2 * v 2 + N.α 3 * v 3) = 0 by
        linear_combination k0)).resolve_left hm
    have hv3 : v 3 = z ^ 2 * v 2 := by
      have : N.α 3 * (v 3 + z ^ 2 * v 2) = 0 := by
        linear_combination (norm := char2_ring) h23 - v 2 * hz'
      linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left hα3
    have hv1' : v 1 = z * v 2 := by
      apply eq_of_sq_eq_sq_charTwo
      simp only [conePf] at hv1
      rw [hv3] at hv1
      linear_combination (norm := char2_ring) hv1
    have hv2' : v 2 ^ 2 * N.B.eval z = 0 := by
      rw [hL v 2, hL v 3, hv3, hv1'] at hv2
      have hBe : N.B.eval z = (N.fp 2).eval z + z ^ 2 * (N.fp 3).eval z := by
        simp [B]
      have hAe : N.α 2 + N.α 3 * z ^ 2 = 0 := by
        linear_combination (norm := char2_ring) -hz'
      rw [hBe, fp_eval, fp_eval]
      linear_combination (norm := char2_ring) hv2 + v 0 * v 2 * hAe
    have hv2z : v 2 = 0 := by
      rcases mul_eq_zero.mp hv2' with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h (hAB z hz)
    rw [hv2z, mul_zero] at hv3 hv1'
    have k3 := key ![0, 0, 0, 1]
    rw [hL ![0, 0, 0, 1] 2, hL ![0, 0, 0, 1] 3, hL v 3] at k3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hv2z, hv3, hv1', one_mul,
      zero_mul, mul_zero, add_zero, zero_add] at k3
    have hv0 : v 0 = 0 := by
      have : m * N.α 3 * v 0 = 0 := by linear_combination k3
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hm
        · exact absurd h hα3
      · exact h
    have hv0' : v = 0 := by
      funext i; fin_cases i <;> simp [hv0, hv1', hv2z, hv3]
    rw [hv0'] at hv
    have := congrArg Pm hv
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    have := congrFun this 0
    simp at this
  refine ⟨l, ?_, fun w => by rw [hlm, hm, zero_mul, add_zero, conePf]⟩
  rintro rfl
  have := hlm (Pm.symm (Pi.single 1 1))
  rw [LinearEquiv.apply_symm_apply] at this
  simp [conePf, hm] at this

end ConeNodes

/-- Every similitude of the cone is induced by a cone-preserving congruence. -/
theorem exists_coneZ_of_similitude [CharP F 2] [IsAlgClosed F]
    (Pm : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) (l : F) (hl : l ≠ 0)
    (hsim : ∀ w, conePf (Pm w) = l * conePf w) :
    ∃ p q r s ν e00 e01 e10 e11 : F, ν ≠ 0 ∧ q * r + p * s ≠ 0 ∧
      ∀ w, Pm w = coneMap p q r s ν e00 e01 e10 e11 w := by
  classical
  set M : Fin 4 → Fin 4 → F := fun i j => Pm (Pi.single j 1) i with hM
  have hPw : ∀ w i, Pm w i = w 0 * M i 0 + w 1 * M i 1 + w 2 * M i 2 + w 3 * M i 3 := by
    intro w i
    conv_lhs => rw [vec4_decomp w]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM]
  have hs : ∀ w : Fin 4 → F, (w 0 * M 1 0 + w 1 * M 1 1 + w 2 * M 1 2 + w 3 * M 1 3) ^ 2 +
      (w 0 * M 2 0 + w 1 * M 2 1 + w 2 * M 2 2 + w 3 * M 2 3) *
        (w 0 * M 3 0 + w 1 * M 3 1 + w 2 * M 3 2 + w 3 * M 3 3) = l * (w 1 ^ 2 + w 2 * w 3) := by
    intro w; have := hsim w; rwa [conePf, hPw, hPw, hPw, conePf] at this
  have s0 := hs ![1, 0, 0, 0]; have s1 := hs ![0, 1, 0, 0]
  have s2 := hs ![0, 0, 1, 0]; have s3 := hs ![0, 0, 0, 1]
  have s02 := hs ![1, 0, 1, 0]; have s03 := hs ![1, 0, 0, 1]
  have s12 := hs ![0, 1, 1, 0]; have s13 := hs ![0, 1, 0, 1]
  have s23 := hs ![0, 0, 1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero,
    zero_add, mul_one, mul_zero, one_pow, zero_pow two_ne_zero] at s0 s1 s2 s3 s02 s03 s12 s13 s23
  have b02 : M 2 0 * M 3 2 + M 2 2 * M 3 0 = 0 := by
    linear_combination (norm := char2_ring) s02 + s0 + s2
  have b03 : M 2 0 * M 3 3 + M 2 3 * M 3 0 = 0 := by
    linear_combination (norm := char2_ring) s03 + s0 + s3
  have b12 : M 2 1 * M 3 2 + M 2 2 * M 3 1 = 0 := by
    linear_combination (norm := char2_ring) s12 + s1 + s2
  have b13 : M 2 1 * M 3 3 + M 2 3 * M 3 1 = 0 := by
    linear_combination (norm := char2_ring) s13 + s1 + s3
  have b23 : M 2 2 * M 3 3 + M 2 3 * M 3 2 = l := by
    linear_combination (norm := char2_ring) s23 + s2 + s3
  have m20 : M 2 0 = 0 := by
    have : M 2 0 * l = 0 := by
      linear_combination (norm := char2_ring) -M 2 0 * b23 + M 2 2 * b03 + M 2 3 * b02
    exact (mul_eq_zero.mp this).resolve_right hl
  have m30 : M 3 0 = 0 := by
    have : M 3 0 * l = 0 := by
      linear_combination (norm := char2_ring) -M 3 0 * b23 + M 3 3 * b02 + M 3 2 * b03
    exact (mul_eq_zero.mp this).resolve_right hl
  have m21 : M 2 1 = 0 := by
    have : M 2 1 * l = 0 := by
      linear_combination (norm := char2_ring) -M 2 1 * b23 + M 2 2 * b13 + M 2 3 * b12
    exact (mul_eq_zero.mp this).resolve_right hl
  have m31 : M 3 1 = 0 := by
    have : M 3 1 * l = 0 := by
      linear_combination (norm := char2_ring) -M 3 1 * b23 + M 3 3 * b12 + M 3 2 * b13
    exact (mul_eq_zero.mp this).resolve_right hl
  rw [m20, m30, mul_zero, add_zero] at s0
  have m10 : M 1 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp s0
  rw [m21, m31, mul_zero, add_zero] at s1
  have hm11 : M 1 1 ≠ 0 := by
    intro h; apply hl; rw [← s1, h]; ring
  have hm00 : M 0 0 ≠ 0 := by
    intro h
    have h0 : Pm (Pi.single 0 1) = 0 := by
      funext i; fin_cases i
      · exact h
      · exact m10
      · exact m20
      · exact m30
    have := Pm.injective (h0.trans (map_zero Pm).symm)
    have := congrFun this 0
    simp at this
  set ν := M 1 1 / M 0 0 with hν
  have hν0 : ν ≠ 0 := div_ne_zero hm11 hm00
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (M 2 2 / ν) (by norm_num : 0 < 2)
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (M 2 3 / ν) (by norm_num : 0 < 2)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (M 3 2 / ν) (by norm_num : 0 < 2)
  obtain ⟨s, hs'⟩ := IsAlgClosed.exists_pow_nat_eq (M 3 3 / ν) (by norm_num : 0 < 2)
  have hp' : ν * p ^ 2 = M 2 2 := by rw [hp]; field_simp
  have hq' : ν * q ^ 2 = M 2 3 := by rw [hq]; field_simp
  have hr' : ν * r ^ 2 = M 3 2 := by rw [hr]; field_simp
  have hs'' : ν * s ^ 2 = M 3 3 := by rw [hs']; field_simp
  have hνM : ν * M 0 0 = M 1 1 := by rw [hν]; field_simp
  have hΔ : q * r + p * s = M 0 0 := by
    apply eq_of_sq_eq_sq_charTwo
    apply mul_left_cancel₀ (pow_ne_zero 2 hν0)
    linear_combination (norm := char2_ring) r ^ 2 * ν * hq' + s ^ 2 * ν * hp' -
      M 2 3 * hr' - M 2 2 * hs'' + b23 - s1 - hνM * (ν * M 0 0 + M 1 1)
  have h12 : ν * (p * r) = M 1 2 := by
    apply eq_of_sq_eq_sq_charTwo
    linear_combination (norm := char2_ring) ν * r ^ 2 * hp' + M 2 2 * hr' + s2
  have h13 : ν * (q * s) = M 1 3 := by
    apply eq_of_sq_eq_sq_charTwo
    linear_combination (norm := char2_ring) ν * s ^ 2 * hq' + M 2 3 * hs'' + s3
  have hΔ0 : q * r + p * s ≠ 0 := by rw [hΔ]; exact hm00
  have hinv : (q * r + p * s) * (q * r + p * s)⁻¹ = 1 := mul_inv_cancel₀ hΔ0
  refine ⟨p, q, r, s, ν, p * M 0 3 / (q * r + p * s), (q * M 0 2 + p * M 0 1) / (q * r + p * s),
    r * M 0 3 / (q * r + p * s), (s * M 0 2 + r * M 0 1) / (q * r + p * s), hν0, hΔ0,
    fun w => ?_⟩
  have c0 : Pm w 0 = coneMap p q r s ν (p * M 0 3 / (q * r + p * s))
      ((q * M 0 2 + p * M 0 1) / (q * r + p * s)) (r * M 0 3 / (q * r + p * s))
      ((s * M 0 2 + r * M 0 1) / (q * r + p * s)) w 0 := by
    rw [hPw]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    linear_combination (norm := char2_ring) w 0 * hΔ + w 1 * M 0 1 * hinv +
      w 2 * M 0 2 * hinv + w 3 * M 0 3 * hinv
  have c1 : Pm w 1 = coneMap p q r s ν (p * M 0 3 / (q * r + p * s))
      ((q * M 0 2 + p * M 0 1) / (q * r + p * s)) (r * M 0 3 / (q * r + p * s))
      ((s * M 0 2 + r * M 0 1) / (q * r + p * s)) w 1 := by
    rw [hPw]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [m10]
    linear_combination (norm := char2_ring) w 1 * hνM + w 1 * ν * hΔ + w 2 * h12 + w 3 * h13
  have c2 : Pm w 2 = coneMap p q r s ν (p * M 0 3 / (q * r + p * s))
      ((q * M 0 2 + p * M 0 1) / (q * r + p * s)) (r * M 0 3 / (q * r + p * s))
      ((s * M 0 2 + r * M 0 1) / (q * r + p * s)) w 2 := by
    rw [hPw]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [m20, m21]
    linear_combination (norm := char2_ring) w 2 * hp' + w 3 * hq'
  have c3 : Pm w 3 = coneMap p q r s ν (p * M 0 3 / (q * r + p * s))
      ((q * M 0 2 + p * M 0 1) / (q * r + p * s)) (r * M 0 3 / (q * r + p * s))
      ((s * M 0 2 + r * M 0 1) / (q * r + p * s)) w 3 := by
    rw [hPw]
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    rw [m30, m31]
    linear_combination (norm := char2_ring) w 2 * hr' + w 3 * hs''
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

end OctonionRank
