import OctonionRank.LowerBound.SixWiseFlatNineLabel

/-! The standard frame of a totally singular first pencil `P = ⟨p,q⟩`. For second inputs `y`
in the common right kernel of `P` and third inputs `z` annihilating every product with a first
factor in `P`, the first input `X y z` kills `y` and `z`, depends bilinearly on `(y,z)`, and
its four coefficient vectors are independent modulo `P`. Also every product with a second
factor `y` is annihilated by `z`. In the frame `P = ⟨e₀,e₁⟩` these inputs have coordinates
`(5,6)` and `(4,7)`, and `X y z = (0,0,z₇y₆,-z₇y₅,0,-z₄y₅,-z₄y₆,0)`. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- The frame generator. -/
def zornFrameGenerator : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] Vec 8 F :=
  LinearMap.mk₂ F (fun y z => ![0, 0, z 7 * y 6, -(z 7 * y 5), 0, -(z 4 * y 5), -(z 4 * y 6), 0])
    (fun y y' z => by funext i; fin_cases i <;> simp <;> ring)
    (fun c y z => by funext i; fin_cases i <;> simp <;> ring)
    (fun y z z' => by funext i; fin_cases i <;> simp <;> ring)
    (fun c y z => by funext i; fin_cases i <;> simp <;> ring)

theorem zornFrameGenerator_apply (y z : Vec 8 F) :
    zornFrameGenerator y z =
      ![0, 0, z 7 * y 6, -(z 7 * y 5), 0, -(z 4 * y 5), -(z 4 * y 6), 0] := rfl

/-- Second inputs killed by both standard pencil generators have only coordinates five and six. -/
theorem frame_kernel_coords {y : Vec 8 F} (hp : zorn (Pi.single 0 1) y = 0)
    (hq : zorn (Pi.single 1 1) y = 0) :
    y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [zorn] using congrFun hp 0
  · simpa [zorn] using congrFun hp 1
  · simpa [zorn] using congrFun hp 2
  · simpa [zorn] using congrFun hp 3
  · simpa [zorn] using congrFun hq 0
  · simpa [zorn] using congrFun hq 1

/-- Third inputs annihilating every product with a standard pencil generator have only
coordinates four and seven. -/
theorem frame_output_coords {z : Vec 8 F} (h0 : ∀ w, dot (zorn (Pi.single 0 1) w) z = 0)
    (h1 : ∀ w, dot (zorn (Pi.single 1 1) w) z = 0) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 5 = 0 ∧ z 6 = 0 := by
  have e0 := h0 (Pi.single 0 1)
  have e1 := h0 (Pi.single 1 1)
  have e2 := h0 (Pi.single 2 1)
  have e3 := h0 (Pi.single 3 1)
  have e5 := h1 (Pi.single 3 1)
  have e6 := h1 (Pi.single 2 1)
  simp [zorn, dot, Fin.sum_univ_succ] at e0 e1 e2 e3 e5 e6
  exact ⟨e0, e1, e2, e3, e5, e6⟩

theorem frame_generator_kills {y z : Vec 8 F}
    (hy : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 7 = 0)
    (hz : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 5 = 0 ∧ z 6 = 0) :
    zorn (zornFrameGenerator y z) y = 0 ∧ (∀ w, dot (zorn (zornFrameGenerator y z) w) z = 0) ∧
      ∀ x, dot (zorn x y) z = 0 := by
  obtain ⟨y0, y1, y2, y3, y4, y7⟩ := hy
  obtain ⟨z0, z1, z2, z3, z5, z6⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [zornFrameGenerator_apply, zorn, y0, y1, y2, y3, y4, y7] <;> ring
  · intro w
    simp [zornFrameGenerator_apply, zorn, dot, Fin.sum_univ_succ, z0, z1, z2, z3, z5, z6]
    ring
  · intro x
    simp [zorn, dot, Fin.sum_univ_succ, y0, y1, y2, y3, y4, y7, z0, z1, z2, z3, z5, z6]

theorem frame_generator_independent {y0 y1 z0 z1 : Vec 8 F}
    (hy0 : y0 0 = 0 ∧ y0 1 = 0 ∧ y0 2 = 0 ∧ y0 3 = 0 ∧ y0 4 = 0 ∧ y0 7 = 0)
    (hy1 : y1 0 = 0 ∧ y1 1 = 0 ∧ y1 2 = 0 ∧ y1 3 = 0 ∧ y1 4 = 0 ∧ y1 7 = 0)
    (hz0 : z0 0 = 0 ∧ z0 1 = 0 ∧ z0 2 = 0 ∧ z0 3 = 0 ∧ z0 5 = 0 ∧ z0 6 = 0)
    (hz1 : z1 0 = 0 ∧ z1 1 = 0 ∧ z1 2 = 0 ∧ z1 3 = 0 ∧ z1 5 = 0 ∧ z1 6 = 0)
    (hyind : LinearIndependent F ![y0, y1]) (hzind : LinearIndependent F ![z0, z1])
    (c00 c01 c10 c11 : F)
    (h : c00 • zornFrameGenerator y0 z0 + c01 • zornFrameGenerator y0 z1 +
      c10 • zornFrameGenerator y1 z0 + c11 • zornFrameGenerator y1 z1 ∈
        Submodule.span F {(Pi.single 0 1 : Vec 8 F), Pi.single 1 1}) :
    c00 = 0 ∧ c01 = 0 ∧ c10 = 0 ∧ c11 = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  have comp (i : Fin 8) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      (c00 • zornFrameGenerator y0 z0 + c01 • zornFrameGenerator y0 z1 +
        c10 • zornFrameGenerator y1 z0 + c11 • zornFrameGenerator y1 z1) i = 0 := by
    rw [← hab]
    simp [hi0, hi1]
  have k2 := comp 2 (by decide) (by decide)
  have k3 := comp 3 (by decide) (by decide)
  have k5 := comp 5 (by decide) (by decide)
  have k6 := comp 6 (by decide) (by decide)
  simp [zornFrameGenerator_apply] at k2 k3 k5 k6
  -- first undo the third inputs
  let u0 : Vec 8 F := c00 • y0 + c10 • y1
  let u1 : Vec 8 F := c01 • y0 + c11 • y1
  have hu (a' : Fin 8) (ha5 : a' = 5 ∨ a' = 6) : u0 a' = 0 ∧ u1 a' = 0 := by
    have hw : u0 a' • z0 + u1 a' • z1 = 0 := by
      funext i
      fin_cases i
      · simp [hz0.1, hz1.1]
      · simp [hz0.2.1, hz1.2.1]
      · simp [hz0.2.2.1, hz1.2.2.1]
      · simp [hz0.2.2.2.1, hz1.2.2.2.1]
      · rcases ha5 with rfl | rfl
        · simp [u0, u1]; linear_combination -k5
        · simp [u0, u1]; linear_combination -k6
      · simp [hz0.2.2.2.2.1, hz1.2.2.2.2.1]
      · simp [hz0.2.2.2.2.2, hz1.2.2.2.2.2]
      · rcases ha5 with rfl | rfl
        · simp [u0, u1]; linear_combination -k3
        · simp [u0, u1]; linear_combination k2
    exact LinearIndependent.pair_iff.mp hzind _ _ hw
  have hu0 : u0 = 0 := by
    funext i
    fin_cases i
    · simp [u0, hy0.1, hy1.1]
    · simp [u0, hy0.2.1, hy1.2.1]
    · simp [u0, hy0.2.2.1, hy1.2.2.1]
    · simp [u0, hy0.2.2.2.1, hy1.2.2.2.1]
    · simp [u0, hy0.2.2.2.2.1, hy1.2.2.2.2.1]
    · exact (hu 5 (Or.inl rfl)).1
    · exact (hu 6 (Or.inr rfl)).1
    · simp [u0, hy0.2.2.2.2.2, hy1.2.2.2.2.2]
  have hu1 : u1 = 0 := by
    funext i
    fin_cases i
    · simp [u1, hy0.1, hy1.1]
    · simp [u1, hy0.2.1, hy1.2.1]
    · simp [u1, hy0.2.2.1, hy1.2.2.1]
    · simp [u1, hy0.2.2.2.1, hy1.2.2.2.1]
    · simp [u1, hy0.2.2.2.2.1, hy1.2.2.2.2.1]
    · exact (hu 5 (Or.inl rfl)).2
    · exact (hu 6 (Or.inr rfl)).2
    · simp [u1, hy0.2.2.2.2.2, hy1.2.2.2.2.2]
  obtain ⟨h00, h10⟩ := LinearIndependent.pair_iff.mp hyind _ _ hu0
  obtain ⟨h01, h11⟩ := LinearIndependent.pair_iff.mp hyind _ _ hu1
  exact ⟨h00, h01, h10, h11⟩

/-- The transpose of a linear endomorphism for the coordinate pairing. -/
def dotTranspose (f : Vec 8 F →ₗ[F] Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun z := fun i => dot (f (Pi.single i 1)) z
  map_add' z z' := by funext i; simp [dot_add_right']
  map_smul' c z := by funext i; simp [dot_smul_right']

theorem dot_dotTranspose (f : Vec 8 F →ₗ[F] Vec 8 F) (u z : Vec 8 F) :
    dot (f u) z = dot u (dotTranspose f z) := dot_map_eq_dot_dual f u z

theorem dotTranspose_injective (f : Vec 8 F ≃ₗ[F] Vec 8 F) :
    Function.Injective (dotTranspose f.toLinearMap) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  change dotTranspose f.toLinearMap z = 0 at hz
  apply vec_eq_zero_of_dot
  intro v
  rw [dot_comm', ← f.apply_symm_apply v]
  change dot (f.toLinearMap (f.symm v)) z = 0
  rw [dot_dotTranspose, hz]
  simp [dot]

/-- The frame of a totally singular first pencil. -/
theorem zorn_singular_pencil_frame [Infinite F] {p q : Vec 8 F} (hp : p ≠ 0)
    (hind : ∀ s : F, q ≠ s • p) (hpn : zornNorm p = 0) (hqn : zornNorm q = 0)
    (hpq : zornPolar p q = 0) :
    ∃ X : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] Vec 8 F,
      (∀ y z, zorn p y = 0 → zorn q y = 0 →
        (∀ x ∈ Submodule.span F {p, q}, ∀ w, dot (zorn x w) z = 0) →
        zorn (X y z) y = 0 ∧ (∀ w, dot (zorn (X y z) w) z = 0) ∧ ∀ x, dot (zorn x y) z = 0) ∧
      (∀ y0 y1 z0 z1, zorn p y0 = 0 → zorn q y0 = 0 → zorn p y1 = 0 → zorn q y1 = 0 →
        (∀ x ∈ Submodule.span F {p, q}, ∀ w, dot (zorn x w) z0 = 0) →
        (∀ x ∈ Submodule.span F {p, q}, ∀ w, dot (zorn x w) z1 = 0) →
        LinearIndependent F ![y0, y1] → LinearIndependent F ![z0, z1] →
        ∀ c00 c01 c10 c11 : F,
          c00 • X y0 z0 + c01 • X y0 z1 + c10 • X y1 z0 + c11 • X y1 z1 ∈
            Submodule.span F {p, q} →
          c00 = 0 ∧ c01 = 0 ∧ c10 = 0 ∧ c11 = 0) := by
  obtain ⟨P, hP, hQ⟩ := zorn_quadFrame_of_two_orthogonal_nulls hp hind hpn hqn hpq
  obtain ⟨g, hgP, _, hgQ, _⟩ := zorn_autotopy_maps_quad_frame zornStandardQuadFrame P
  change g.first (Pi.single 0 1) = P.u₁ at hgP
  change g.first (Pi.single 1 1) = P.u₂ at hgQ
  rw [hP] at hgP
  rw [hQ] at hgQ
  let T := dotTranspose g.output.toLinearMap
  let X : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] Vec 8 F :=
    (zornFrameGenerator.compl₁₂ g.second.symm.toLinearMap T).compr₂ g.first.toLinearMap
  have hX (y z : Vec 8 F) : X y z = g.first (zornFrameGenerator (g.second.symm y) (T z)) := rfl
  have hspan : Submodule.span F {p, q} =
      (Submodule.span F {(Pi.single 0 1 : Vec 8 F), Pi.single 1 1}).map g.first.toLinearMap := by
    rw [Submodule.map_span, Set.image_pair]
    change _ = Submodule.span F {g.first (Pi.single 0 1), g.first (Pi.single 1 1)}
    rw [hgP, hgQ]
  have hker (y : Vec 8 F) (h1 : zorn p y = 0) (h2 : zorn q y = 0) :
      (g.second.symm y) 0 = 0 ∧ (g.second.symm y) 1 = 0 ∧ (g.second.symm y) 2 = 0 ∧
        (g.second.symm y) 3 = 0 ∧ (g.second.symm y) 4 = 0 ∧ (g.second.symm y) 7 = 0 := by
    apply frame_kernel_coords
    · apply g.output.injective
      rw [← g.law, hgP, g.second.apply_symm_apply, h1, map_zero]
    · apply g.output.injective
      rw [← g.law, hgQ, g.second.apply_symm_apply, h2, map_zero]
  have hout (z : Vec 8 F) (h : ∀ x ∈ Submodule.span F {p, q}, ∀ w, dot (zorn x w) z = 0) :
      (T z) 0 = 0 ∧ (T z) 1 = 0 ∧ (T z) 2 = 0 ∧ (T z) 3 = 0 ∧ (T z) 5 = 0 ∧ (T z) 6 = 0 := by
    apply frame_output_coords
    · intro w
      rw [← dot_dotTranspose]
      change dot (g.output (zorn (Pi.single 0 1) w)) z = 0
      rw [← g.law, hgP]
      exact h p (Submodule.subset_span (Set.mem_insert _ _)) _
    · intro w
      rw [← dot_dotTranspose]
      change dot (g.output (zorn (Pi.single 1 1) w)) z = 0
      rw [← g.law, hgQ]
      exact h q (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) _
  refine ⟨X, ?_, ?_⟩
  · intro y z h1 h2 hz
    obtain ⟨k1, k2, k3⟩ := frame_generator_kills (hker y h1 h2) (hout z hz)
    refine ⟨?_, ?_, ?_⟩
    · rw [hX, ← g.second.apply_symm_apply y, g.law, g.second.symm_apply_apply, k1, map_zero]
    · intro w
      rw [hX, ← g.second.apply_symm_apply w, g.law]
      change dot (g.output.toLinearMap _) z = 0
      rw [dot_dotTranspose]
      exact k2 _
    · intro x
      rw [← g.first.apply_symm_apply x, ← g.second.apply_symm_apply y, g.law]
      change dot (g.output.toLinearMap _) z = 0
      rw [dot_dotTranspose]
      exact k3 _
  · intro y0 y1 z0 z1 hy0p hy0q hy1p hy1q hz0 hz1 hyind hzind c00 c01 c10 c11 hc
    have hyind' : LinearIndependent F ![g.second.symm y0, g.second.symm y1] := by
      have h := hyind.map' g.second.symm.toLinearMap (LinearEquiv.ker _)
      have he : (g.second.symm.toLinearMap ∘ ![y0, y1]) =
          ![g.second.symm y0, g.second.symm y1] := by
        funext i
        fin_cases i <;> rfl
      rwa [he] at h
    have hzind' : LinearIndependent F ![T z0, T z1] := by
      have h := hzind.map' T (LinearMap.ker_eq_bot.mpr (dotTranspose_injective g.output))
      have he : (T ∘ ![z0, z1]) = ![T z0, T z1] := by
        funext i
        fin_cases i <;> rfl
      rwa [he] at h
    apply frame_generator_independent (hker y0 hy0p hy0q) (hker y1 hy1p hy1q) (hout z0 hz0)
      (hout z1 hz1) hyind' hzind' c00 c01 c10 c11
    rw [hspan] at hc
    obtain ⟨v, hv, hve⟩ := hc
    have hv' : v = c00 • zornFrameGenerator (g.second.symm y0) (T z0) +
        c01 • zornFrameGenerator (g.second.symm y0) (T z1) +
        c10 • zornFrameGenerator (g.second.symm y1) (T z0) +
        c11 • zornFrameGenerator (g.second.symm y1) (T z1) := by
      apply g.first.injective
      change g.first v = _ at hve
      rw [hve, hX, hX, hX, hX]
      simp only [map_add, map_smul]
    rwa [← hv']

end SixWiseFlat

end OctonionRank
