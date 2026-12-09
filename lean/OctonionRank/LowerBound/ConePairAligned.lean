import OctonionRank.LowerBound.ConePairCompare

/-! Two Hodge-paired cone sides with the same node coordinates, the first in a ruling chart,
do not exist. The last diagonal coefficients agree (`compare_last`), so the entry `(2,3)` and
the sum of the entries `(0,2)` and `(1,3)` of the paired dyads agree; hence the pairing matrix
has the block form of `pairing_block`. The mixed entries of the second dyads are then explicit
functions of the first dyads up to a function of the node, and two contractions give the node
equations of `cone_pair_final`. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

theorem eq_altOf {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    M = altOf (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  obtain ⟨hd, hs⟩ := hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altOf, hd] <;> exact hs _ _

/-- A mixed entry of the pairing when the last two rows of the pairing matrix vanish on the
last two columns. -/
theorem hodgePsi_altOf_entry (Y : Matrix (Fin 4) (Fin 4) F) (c m01 m02 m03 m12 m13 m23 : F)
    (i j : Fin 4) (hj2 : Y j 2 = 0) (hj3 : Y j 3 = 0) :
    hodgePsi Y c (altOf m01 m02 m03 m12 m13 m23) i j =
      c * (m23 * (Y i 0 * Y j 1 + Y i 1 * Y j 0) + Y i 2 * (m13 * Y j 0 + m03 * Y j 1) +
        Y i 3 * (m12 * Y j 0 + m02 * Y j 1)) := by
  rw [hodgePsi, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_four, hodgeAlt, altOf, hj2, hj3]
  ring

/-- The explicit mixed transport. -/
def mixedPhi (Y : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4) (M : Matrix (Fin 4) (Fin 4) F) : F :=
  M 2 3 * (Y i 0 * Y j 1 + Y i 1 * Y j 0) + Y i 2 * (M 1 3 * Y j 0 + M 0 3 * Y j 1) +
    Y i 3 * (M 1 2 * Y j 0 + M 0 2 * Y j 1)

/-- The four mixed entries. -/
def mixedLin : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 4 → F) where
  toFun M := ![M 0 2, M 0 3, M 1 2, M 1 3]
  map_add' M N := by funext k; fin_cases k <;> simp
  map_smul' a M := by funext k; fin_cases k <;> simp

/-- The four transported mixed entries. -/
def mixedPhiLin (Y : Matrix (Fin 4) (Fin 4) F) (c : F) :
    Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 4 → F) where
  toFun M := c • ![mixedPhi Y 0 2 M, mixedPhi Y 0 3 M, mixedPhi Y 1 2 M, mixedPhi Y 1 3 M]
  map_add' M N := by funext k; fin_cases k <;> simp [mixedPhi] <;> ring
  map_smul' a M := by funext k; fin_cases k <;> simp [mixedPhi] <;> ring

namespace RegularSide

variable {s₁ s₂ : RegularSide F}

theorem ConeSide.diag_eq [CharP F 2] {s : RegularSide F} (h : s.ConeSide) (t : Fin 10)
    (j : Fin 4) : s.dyad t j j = h.nodes.L (h.nodes.w t) j := by
  have := congrFun (h.exists_L.choose_spec t) j
  change h.nodes.L (h.nodes.w t) j = diag4 (s.dyad t) j at this
  rw [this]
  fin_cases j <;> rfl

/-- Two Hodge-paired cone sides with equal node coordinates, the first in a ruling chart. -/
theorem cone_cone_aligned_false [CharP F 2] [IsAlgClosed F] (hp : HodgePaired s₁ s₂)
    (h₁ : s₁.ConeSide) (h₂ : s₂.ConeSide) (hw : ∀ t, h₂.nodes.w t = h₁.nodes.w t)
    (hα3 : h₁.nodes.α 3 ≠ 0) (hc : ∀ t, h₁.nodes.w t 2 ≠ 0)
    (hinj : Function.Injective h₁.nodes.nx)
    (hAB : ∀ z, h₁.nodes.A.eval z = 0 → h₁.nodes.B.eval z ≠ 0) : False := by
  classical
  obtain ⟨hα, Y, c, -, -, hA⟩ := hp
  have hx : ∀ t, h₂.nodes.nx t = h₁.nodes.nx t := fun t => by simp [ConeNodes.nx, hw]
  have ha : ∀ t, h₂.nodes.na t = h₁.nodes.na t := fun t => by simp [ConeNodes.na, hw]
  have hc₂ : ∀ t, h₂.nodes.w t 2 ≠ 0 := fun t => by rw [hw]; exact hc t
  have hT : ∀ t, s₂.dyad t 3 3 = s₁.dyad t 3 3 := fun t => by
    rw [h₂.diag_eq, h₁.diag_eq]
    exact ConeNodes.compare_last h₁.nodes h₂.nodes hw hα3 hc hinj hAB t
  have ent₁ := fun t => h₁.node_entries t (hc t)
  have ent₂ := fun t => h₂.node_entries t (hc₂ t)
  -- two invariant functionals
  have h23 : ∀ M, IsAltMatrix M → hodgePsi Y c M 2 3 = M 2 3 := by
    apply pair_transfer hα hA (entryLin 2 3) (entryLin 2 3)
    intro t
    obtain ⟨-, -, -, e₁, -⟩ := ent₁ t
    obtain ⟨-, -, -, e₂, -⟩ := ent₂ t
    simp only [entryLin_apply]
    rw [e₁, e₂, hx, hT]
  have h02 : ∀ M, IsAltMatrix M →
      hodgePsi Y c M 0 2 + hodgePsi Y c M 1 3 = M 0 2 + M 1 3 := by
    have key := pair_transfer hα hA (entryLin 0 2 + entryLin 1 3) (entryLin 0 2 + entryLin 1 3)
      (fun t => by
        obtain ⟨e₁, -, f₁, -, -⟩ := ent₁ t
        obtain ⟨e₂, -, f₂, -, -⟩ := ent₂ t
        simp only [LinearMap.add_apply, entryLin_apply]
        rw [e₁, e₂, f₁, f₂, hx, ha, hT]
        char2_ring)
    intro M hM
    simpa only [LinearMap.add_apply, entryLin_apply] using key M hM
  obtain ⟨y22, y23, y32, y33, y20, y21, y30, y31, hdet⟩ := pairing_block Y c h23 h02
  -- the mixed entries
  have hg : ∀ M, IsAltMatrix M → mixedLin (hodgePsi Y c M) = mixedPhiLin Y c M := by
    intro M hM
    have q : ∀ i j, Y j 2 = 0 → Y j 3 = 0 → hodgePsi Y c M i j = c * mixedPhi Y i j M := by
      intro i j h2 h3
      rw [eq_altOf hM, hodgePsi_altOf_entry _ _ _ _ _ _ _ _ _ _ h2 h3]
      simp [mixedPhi, altOf]
    funext k
    fin_cases k <;> simp [mixedLin, mixedPhiLin, q, y22, y23, y32, y33]
  obtain ⟨K, hK⟩ := pair_factor hα hA h₁.ind h₁.four (mixedPhiLin Y c) mixedLin hg
  have hKw : ∀ t, K (polarPart (s₁.dyad t)) = h₁.nodes.w t 2 •
      K (embedCone ![h₁.nodes.na t, h₁.nodes.nx t, 1, h₁.nodes.nx t ^ 2]) := fun t => by
    rw [← map_smul, ← map_smul, ← h₁.nodes.node_point t (hc t)]
    show _ = K (embedCone (coneCoords (polarPart (s₁.dyad t))))
    rw [embedCone_coneCoords (polar_isAlt s₁ t) (h₁.cone t)]
  apply h₁.nodes.cone_pair_final hα3 hc hinj hAB c (Y 0 2) (Y 0 3) (Y 1 2) (Y 1 3)
    ((Y 0 0 * Y 1 2 + Y 0 1 * Y 1 3) * (c * Y 0 3) + (Y 0 0 * Y 0 2 + Y 0 1 * Y 0 3) * (c * Y 1 3))
    ((Y 1 0 * Y 1 2 + Y 1 1 * Y 1 3) * (c * Y 0 3) + (Y 1 0 * Y 0 2 + Y 1 1 * Y 0 3) * (c * Y 1 3))
    ((Y 0 0 * Y 1 2 + Y 0 1 * Y 1 3) * Y 0 2 + (Y 0 0 * Y 0 2 + Y 0 1 * Y 0 3) * Y 1 2)
    ((Y 1 0 * Y 1 2 + Y 1 1 * Y 1 3) * Y 0 2 + (Y 1 0 * Y 0 2 + Y 1 1 * Y 0 3) * Y 1 2) hdet
    ((c * Y 0 3) • (LinearMap.proj 0).comp (K.comp embedCone) +
      (c * Y 1 3) • (LinearMap.proj 1).comp (K.comp embedCone))
    ((c * Y 0 3) • (LinearMap.proj 2).comp (K.comp embedCone) +
      (c * Y 1 3) • (LinearMap.proj 3).comp (K.comp embedCone))
    (Y 0 2 • (LinearMap.proj 0).comp (K.comp embedCone) +
      Y 1 2 • (LinearMap.proj 1).comp (K.comp embedCone))
    (Y 0 2 • (LinearMap.proj 2).comp (K.comp embedCone) +
      Y 1 2 • (LinearMap.proj 3).comp (K.comp embedCone))
  intro t
  have hκ0 : h₁.nodes.w t 2 ≠ 0 := hc t
  obtain ⟨d02, d12, d13, d23, d00, dS, d33⟩ := ent₁ t
  obtain ⟨d02', d12', d13', d23', -, -, -⟩ := ent₂ t
  simp only [hx, ha, hT t] at d02' d12' d13' d23'
  obtain ⟨r, hr⟩ : ∃ r, s₁.dyad t 0 3 = h₁.nodes.w t 2 * r :=
    ⟨s₁.dyad t 0 3 / h₁.nodes.w t 2, by field_simp⟩
  obtain ⟨r', hr'⟩ : ∃ r', s₂.dyad t 0 3 = h₁.nodes.w t 2 * r' :=
    ⟨s₂.dyad t 0 3 / h₁.nodes.w t 2, by field_simp⟩
  have hKt := hK t
  rw [hKw t] at hKt
  have E0 := congrFun hKt 0; have E1 := congrFun hKt 1
  have E2 := congrFun hKt 2; have E3 := congrFun hKt 3
  simp only [mixedLin, mixedPhiLin, mixedPhi, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, y20, y21, y30, y31] at E0 E1 E2 E3
  simp only [d12', d13', d02', d23, d12, d13, d02, hr, hr', d33] at E0 E1 E2 E3
  rw [hr, d33, dS] at d00
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    LinearMap.proj_apply]
  refine ⟨r, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hκ0)
    linear_combination (norm := char2_ring) d00
  · apply mul_left_cancel₀ hκ0
    linear_combination (norm := char2_ring) (h₁.nodes.nx t * (c * Y 0 3)) * E0 +
      (h₁.nodes.nx t * (c * Y 1 3)) * E1 + (c * Y 0 3) * E2 + (c * Y 1 3) * E3 +
      h₁.nodes.w t 2 * r * c * (Y 0 3 * h₁.nodes.nx t ^ 2 + Y 0 2 * h₁.nodes.nx t +
        Y 1 3 * h₁.nodes.nx t + Y 1 2) * hdet
  · apply mul_left_cancel₀ hκ0
    linear_combination (norm := char2_ring)
      c * ((h₁.nodes.nx t * (h₁.nodes.nx t * Y 0 3 + Y 0 2)) * E0 +
        (h₁.nodes.nx t * (h₁.nodes.nx t * Y 1 3 + Y 1 2)) * E1 +
        (h₁.nodes.nx t * Y 0 3 + Y 0 2) * E2 + (h₁.nodes.nx t * Y 1 3 + Y 1 2) * E3) +
      h₁.nodes.w t 2 * h₁.nodes.na t * (h₁.nodes.na t * h₁.nodes.α 3 +
        (h₁.nodes.fp 3).eval (h₁.nodes.nx t)) * c *
        (Y 0 3 * h₁.nodes.nx t ^ 2 + Y 0 2 * h₁.nodes.nx t + Y 1 3 * h₁.nodes.nx t + Y 1 2) * hdet

end RegularSide

end OctonionRank
