import OctonionRank.LowerBound.CoincidentReducePoly

/-! The Möbius change of the `(A, B)` basis of a `CuspCore` in characteristic two.  For
`a d + b c ≠ 0` the substitution `(s, t) ↦ (a s + b t, c s + d t)` of the homogeneous parameter
acts by `xA' = d² xA + b² xB`, `xB' = c² xA + a² xB` (cross terms vanish in characteristic two),
`lA' = d lA + b lB`, `lB' = c lA + a lB`, and likewise on `mA, mB`; the parameters become
`τ' = (a τ + c)/(b τ + d)`, finite as long as `b τₜ + d ≠ 0` at every label.  All the other
data (`x3, y3, l3, m3, c0`, the labels) are kept, the Hodge coefficients are rewritten in the new
basis, and every axiom of `CuspCore` is preserved. -/

namespace OctonionRank

variable {F : Type*} [Field F]

theorem dot_comb2 (g0 g1 : F) (u v r : Vec 4 F) :
    dot (g0 • u + g1 • v) r = g0 * dot u r + g1 * dot v r := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Replacing the first two of four independent vectors by an invertible combination. -/
theorem li4_mix {u v w z : Vec 4 F} (h : LinearIndependent F ![u, v, w, z]) (s0 s1 s2 s3 : F)
    (hs : s0 * s3 - s1 * s2 ≠ 0) :
    LinearIndependent F ![s0 • u + s1 • v, s2 • u + s3 • v, w, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have k := Fintype.linearIndependent_iff.mp h
    ![g 0 * s0 + g 1 * s2, g 0 * s1 + g 1 * s3, g 2, g 3] (by
      rw [Fin.sum_univ_four] at hg ⊢
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
      rw [← hg]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1 k2 k3
  have e0 : g 0 * (s0 * s3 - s1 * s2) = 0 := by linear_combination s3 * k0 - s2 * k1
  have e1 : g 1 * (s0 * s3 - s1 * s2) = 0 := by linear_combination s0 * k1 - s1 * k0
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_right hs
  · exact (mul_eq_zero.mp e1).resolve_right hs
  · exact k2
  · exact k3

/-- Replacing the first two of three independent vectors by an invertible combination. -/
theorem li3_mix {u v w : Vec 4 F} (h : LinearIndependent F ![u, v, w]) (s0 s1 s2 s3 : F)
    (hs : s0 * s3 - s1 * s2 ≠ 0) :
    LinearIndependent F ![s0 • u + s1 • v, s2 • u + s3 • v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have k := Fintype.linearIndependent_iff.mp h
    ![g 0 * s0 + g 1 * s2, g 0 * s1 + g 1 * s3, g 2] (by
      rw [Fin.sum_univ_three] at hg ⊢
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
      rw [← hg]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1 k2
  have e0 : g 0 * (s0 * s3 - s1 * s2) = 0 := by linear_combination s3 * k0 - s2 * k1
  have e1 : g 1 * (s0 * s3 - s1 * s2) = 0 := by linear_combination s0 * k1 - s1 * k0
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_right hs
  · exact (mul_eq_zero.mp e1).resolve_right hs
  · exact k2

variable [CharP F 2]

theorem sq_ne_of_det {a b c d : F} (hΔ : a * d + b * c ≠ 0) : a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 ≠ 0 := by
  intro h
  apply hΔ
  have : (a * d + b * c) ^ 2 = 0 := by
    linear_combination h + a * b * c * d * two_eq_zero_field (F := F)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- Rewriting `u xA + v xB` in the new basis. -/
theorem comb_eq {a b c d : F} (hΔ : a * d + b * c ≠ 0) (u v X Y : F) :
    (u * a ^ 2 + v * c ^ 2) / (a * d + b * c) ^ 2 * (d ^ 2 * X + b ^ 2 * Y) +
      (u * b ^ 2 + v * d ^ 2) / (a * d + b * c) ^ 2 * (c ^ 2 * X + a ^ 2 * Y) = u * X + v * Y := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (pow_ne_zero 2 hΔ)]
  linear_combination (-X*a*b*c*d*u + X*c^2*d^2*v + Y*a^2*b^2*u - Y*a*b*c*d*v) *
    two_eq_zero_field (F := F)

/-- The conic (full-span) condition is preserved by the change of basis of the first two
coordinates. -/
theorem conic_transfer {X Y Z : Fin 10 → F} {a b c d : F} (hΔ : a * d + b * c ≠ 0)
    (H : ∀ A B C E G K : F, (∀ t, A * X t ^ 2 + B * Y t ^ 2 + C * Z t ^ 2 + E * (X t * Y t) +
      G * (X t * Z t) + K * (Y t * Z t) = 0) →
        A = 0 ∧ B = 0 ∧ C = 0 ∧ E = 0 ∧ G = 0 ∧ K = 0)
    (A B C E G K : F)
    (h : ∀ t, A * (d ^ 2 * X t + b ^ 2 * Y t) ^ 2 + B * (c ^ 2 * X t + a ^ 2 * Y t) ^ 2 +
      C * Z t ^ 2 + E * ((d ^ 2 * X t + b ^ 2 * Y t) * (c ^ 2 * X t + a ^ 2 * Y t)) +
      G * ((d ^ 2 * X t + b ^ 2 * Y t) * Z t) + K * ((c ^ 2 * X t + a ^ 2 * Y t) * Z t) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ E = 0 ∧ G = 0 ∧ K = 0 := by
  have two := two_eq_zero_field (F := F)
  have hw := sq_ne_of_det hΔ
  obtain ⟨hA1, hB1, hC, hE1, hG1, hK1⟩ := H (A * d ^ 4 + B * c ^ 4 + E * c ^ 2 * d ^ 2)
    (A * b ^ 4 + B * a ^ 4 + E * a ^ 2 * b ^ 2) C (E * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2))
    (G * d ^ 2 + K * c ^ 2) (G * b ^ 2 + K * a ^ 2) (fun t => by
      linear_combination h t + (-A * X t * Y t * b ^ 2 * d ^ 2 - B * X t * Y t * a ^ 2 * c ^ 2) * two)
  have hE : E = 0 := (mul_eq_zero.mp hE1).resolve_right hw
  subst hE
  have hA : A * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) ^ 2 = 0 := by
    linear_combination a ^ 4 * hA1 - c ^ 4 * hB1 +
      (A*a^2*b^2*c^2*d^2 + A*b^4*c^4) * two
  have hB : B * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) ^ 2 = 0 := by
    linear_combination d ^ 4 * hB1 - b ^ 4 * hA1 +
      (B*a^2*b^2*c^2*d^2 + B*b^4*c^4) * two
  have hG : G * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) = 0 := by
    linear_combination a ^ 2 * hG1 - c ^ 2 * hK1 + G * b ^ 2 * c ^ 2 * two
  have hK : K * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) = 0 := by
    linear_combination d ^ 2 * hK1 - b ^ 2 * hG1 + K * b ^ 2 * c ^ 2 * two
  exact ⟨(mul_eq_zero.mp hA).resolve_right (pow_ne_zero 2 hw),
    (mul_eq_zero.mp hB).resolve_right (pow_ne_zero 2 hw), hC, rfl,
    (mul_eq_zero.mp hG).resolve_right hw, (mul_eq_zero.mp hK).resolve_right hw⟩

namespace CuspCore

variable (D : CuspCore F) {a b c d : F}

theorem mob_par1 (hτ : ∀ t, b * D.τ t + d ≠ 0) (t : Fin 10) :
    dot (c ^ 2 • D.xA + a ^ 2 • D.xB) (D.r t) +
      ((a * D.τ t + c) / (b * D.τ t + d)) ^ 2 * dot (d ^ 2 • D.xA + b ^ 2 • D.xB) (D.r t) = 0 := by
  rw [dot_comb2, dot_comb2, div_pow, div_mul_eq_mul_div, add_div' _ _ _ (pow_ne_zero 2 (hτ t)),
    div_eq_zero_iff]
  left
  set X := dot D.xA (D.r t)
  set τ := D.τ t
  linear_combination (a ^ 2 * (b * τ + d) ^ 2 + b ^ 2 * (a * τ + c) ^ 2) * D.par1 t +
    (-X*a^2*b^2*τ^4 - X*a^2*b*d*τ^3 - X*a*b^2*c*τ^3 + X*a*c*d^2*τ + X*b*c^2*d*τ + X*c^2*d^2) *
      two_eq_zero_field (F := F)

theorem mob_par_lin (hτ : ∀ t, b * D.τ t + d ≠ 0) {uA uB : Vec 4 F} (t : Fin 10)
    (hp : dot uB (D.r t) + D.τ t * dot uA (D.r t) = 0) :
    dot (c • uA + a • uB) (D.r t) +
      (a * D.τ t + c) / (b * D.τ t + d) * dot (d • uA + b • uB) (D.r t) = 0 := by
  rw [dot_comb2, dot_comb2, div_mul_eq_mul_div, add_div' _ _ _ (hτ t), div_eq_zero_iff]
  left
  set L := dot uA (D.r t)
  set τ := D.τ t
  linear_combination (a * (b * τ + d) + b * (a * τ + c)) * hp +
    (-L*a*b*τ^2 + L*c*d) * two_eq_zero_field (F := F)

theorem mob_split {uA uB u3 z : Vec 4 F} (t : Fin 10)
    (hp : dot uB (D.r t) + D.τ t * dot uA (D.r t) = 0)
    (hs : dot D.xA (D.r t) * dot u3 (D.r t) ^ 2 = dot z (D.r t) * dot uA (D.r t) ^ 2) :
    dot (d ^ 2 • D.xA + b ^ 2 • D.xB) (D.r t) * dot u3 (D.r t) ^ 2 =
      dot z (D.r t) * dot (d • uA + b • uB) (D.r t) ^ 2 := by
  rw [dot_comb2, dot_comb2]
  set L := dot uA (D.r t)
  set M := dot uB (D.r t)
  set Z := dot z (D.r t)
  set S := dot u3 (D.r t) ^ 2
  set τ := D.τ t
  linear_combination b ^ 2 * S * D.par1 t + (d ^ 2 - b ^ 2 * τ ^ 2) * hs -
    Z * b * (2 * d * L + b * M - b * τ * L) * hp +
    (-L^2*Z*b^2*τ^2 + L^2*Z*b*d*τ) * two_eq_zero_field (F := F)

/-- The Möbius change of the `(A, B)` basis. -/
noncomputable def mobius (a b c d : F) (hΔ : a * d + b * c ≠ 0) (hτ : ∀ t, b * D.τ t + d ≠ 0) :
    CuspCore F where
  r := D.r
  four := D.four
  xA := d ^ 2 • D.xA + b ^ 2 • D.xB
  xB := c ^ 2 • D.xA + a ^ 2 • D.xB
  x3 := D.x3
  y3 := D.y3
  lA := d • D.lA + b • D.lB
  lB := c • D.lA + a • D.lB
  l3 := D.l3
  mA := d • D.mA + b • D.mB
  mB := c • D.mA + a • D.mB
  m3 := D.m3
  c0 := D.c0
  α := (D.α * a ^ 2 + D.β * c ^ 2) / (a * d + b * c) ^ 2
  β := (D.α * b ^ 2 + D.β * d ^ 2) / (a * d + b * c) ^ 2
  α' := (D.α' * a ^ 2 + D.β' * c ^ 2) / (a * d + b * c) ^ 2
  β' := (D.α' * b ^ 2 + D.β' * d ^ 2) / (a * d + b * c) ^ 2
  τ := fun t => (a * D.τ t + c) / (b * D.τ t + d)
  par1 := D.mob_par1 hτ
  par2 := fun t => D.mob_par_lin hτ t (D.par2 t)
  par3 := fun t => D.mob_par_lin hτ t (D.par3 t)
  splitP := fun t => D.mob_split t (D.par2 t) (D.splitP t)
  splitM := fun t => D.mob_split t (D.par3 t) (D.splitM t)
  hodge := fun t => by
    rw [dot_comb2, dot_comb2, comb_eq hΔ, comb_eq hΔ]
    exact D.hodge t
  hodge_ne := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hΔ)] at h1 h2
    have hw := sq_ne_of_det hΔ
    have e1 : D.α' * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) = 0 := by
      linear_combination d ^ 2 * h1 + c ^ 2 * h2 + (-D.β' * c ^ 2 * d ^ 2) *
        two_eq_zero_field (F := F)
    have e2 : D.β' * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) = 0 := by
      linear_combination b ^ 2 * h1 + a ^ 2 * h2 + (-a ^ 2 * D.α' * b ^ 2) *
        two_eq_zero_field (F := F)
    rcases D.hodge_ne with h | h
    · exact h ((mul_eq_zero.mp e1).resolve_right hw)
    · exact h ((mul_eq_zero.mp e2).resolve_right hw)
  conicP := fun A B C E G K h => conic_transfer hΔ D.conicP A B C E G K fun t => by
    have := h t
    rw [dot_comb2, dot_comb2] at this
    exact this
  conicM := fun A B C E G K h => conic_transfer hΔ D.conicM A B C E G K fun t => by
    have := h t
    rw [dot_comb2, dot_comb2] at this
    exact this
  indepM := li4_mix D.indepM _ _ _ _ (by
    have := sq_ne_of_det hΔ
    intro h0; apply this
    linear_combination h0 + b ^ 2 * c ^ 2 * two_eq_zero_field (F := F))
  indepL := li3_mix D.indepL _ _ _ _ (by
    intro h0; apply hΔ
    linear_combination h0 + b * c * two_eq_zero_field (F := F))
  indepL' := li3_mix D.indepL' _ _ _ _ (by
    intro h0; apply hΔ
    linear_combination h0 + b * c * two_eq_zero_field (F := F))

end CuspCore

end OctonionRank
