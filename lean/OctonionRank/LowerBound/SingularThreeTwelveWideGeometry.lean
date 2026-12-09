import OctonionRank.LowerBound.SingularThreeTwelveNullSpans
import OctonionRank.LowerBound.SingularThreeTwelveGaleSetup

/-! Coordinate subspaces around the canonical totally singular three-space and a kernel
intersection obstruction. If a subspace of dimension at least three, killed by at least four
labels active on `⟨e₀,e₁,e₂⟩`, lies in the left kernel of a second input from the scalar block
and in the kernel of left multiplication by the partner of an output covector from the vector
block, then a decomposition with eleven labels on the three-space cannot exist. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

/-- Vectors with prescribed zero coordinates. -/
def sttCoordKernel (s : Finset (Fin 8)) : Submodule F (Vec 8 F) where
  carrier := {x | ∀ j ∈ s, x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := rfl
  smul_mem' c x hx j hj := by simp [hx j hj]

theorem mem_sttCoordKernel (s : Finset (Fin 8)) (x : Vec 8 F) :
    x ∈ sttCoordKernel (F := F) s ↔ ∀ j ∈ s, x j = 0 := Iff.rfl

theorem finrank_sttCoordKernel (s : Finset (Fin 8)) :
    finrank F (sttCoordKernel (F := F) s) = 8 - s.card := by
  classical
  let π : Vec 8 F →ₗ[F] (s → F) := LinearMap.pi (fun j : s => LinearMap.proj j.1)
  have hker : LinearMap.ker π = sttCoordKernel s := by
    ext x
    simp only [LinearMap.mem_ker, mem_sttCoordKernel]
    constructor
    · intro h j hj; exact congrFun h ⟨j, hj⟩
    · intro h; funext j; exact h j.1 j.2
  have hsurj : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨fun i => if h : i ∈ s then v ⟨i, h⟩ else 0, ?_⟩
    funext j
    simp [π, j.2]
  have h := π.finrank_range_add_finrank_ker
  rw [hsurj, hker, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- The scalar block `P = (y₀,0,0,0,y₄,y₅,y₆,0)` of second inputs. -/
abbrev sttScalarBlock : Submodule F (Vec 8 F) := sttCoordKernel {1, 2, 3, 7}
/-- The output covectors on the vector block and the last coordinate. -/
abbrev sttVectorCoBlock : Submodule F (Vec 8 F) := sttCoordKernel {0, 1, 2, 6}
/-- The totally singular four-space `⟨e₀,e₁,e₂,e₆⟩`. -/
abbrev sttUOne : Submodule F (Vec 8 F) := sttCoordKernel {3, 4, 5, 7}
/-- The totally singular four-space `⟨e₀,e₁,e₂,e₃⟩`. -/
abbrev sttUTwo : Submodule F (Vec 8 F) := sttCoordKernel {4, 5, 6, 7}

/-- Right multiplication as a linear map. -/
noncomputable def sttZornRight (y : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun x := zorn x y
  map_add' x z := zorn_add_left x z y
  map_smul' c x := zorn_smul_left c x y

theorem stt_conj_zero : zornConjugate (0 : Vec 8 F) = 0 := by
  funext j; fin_cases j <;> simp [zornConjugate]

theorem finrank_ker_zornRight_le {y : Vec 8 F} (hy : y ≠ 0) (hn : zornNorm y = 0) :
    finrank F (LinearMap.ker (sttZornRight y)) ≤ 4 := by
  have hmap : (LinearMap.ker (sttZornRight y)).map (stt_zornConjugateEquiv (F := F)).toLinearMap ≤
      LinearMap.ker (zornLeft (zornConjugate y)) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    change zorn (zornConjugate y) (zornConjugate x) = 0
    rw [← zorn_conjugate_product]
    change zorn x y = 0 at hx
    rw [hx, stt_conj_zero]
  have h1 := Submodule.finrank_mono hmap
  rw [LinearEquiv.finrank_map_eq, zornLeft_ker_finrank_null (zornConjugate_ne_zero hy)
    (by rw [zornNorm_conjugate, hn])] at h1
  exact h1

theorem scalarBlock_null {y : Vec 8 F} (hy : y ∈ (sttScalarBlock : Submodule F (Vec 8 F))) :
    zornNorm y = 0 := by
  have h1 := hy 1 (by decide); have h2 := hy 2 (by decide)
  have h3 := hy 3 (by decide); have h7 := hy 7 (by decide)
  simp [zornNorm, h1, h2, h3, h7]

theorem vectorCoBlock_null {ζ : Vec 8 F} (hζ : ζ ∈ (sttVectorCoBlock : Submodule F (Vec 8 F))) :
    zornNorm ζ = 0 := by
  have h0 := hζ 0 (by decide); have h1 := hζ 1 (by decide)
  have h2 := hζ 2 (by decide); have h6 := hζ 6 (by decide)
  simp [zornNorm, h0, h1, h2, h6]

/-- On `⟨e₀,e₁,e₂,e₃⟩`, products with the scalar block only have a zeroth coordinate. -/
theorem zorn_uTwo_scalarBlock {x y : Vec 8 F} (hx : x ∈ (sttUTwo : Submodule F (Vec 8 F)))
    (hy : y ∈ (sttScalarBlock : Submodule F (Vec 8 F))) :
    zorn x y = Pi.single 0 (zorn x y 0) := by
  have x4 := hx 4 (by decide); have x5 := hx 5 (by decide)
  have x6 := hx 6 (by decide); have x7 := hx 7 (by decide)
  have y1 := hy 1 (by decide); have y2 := hy 2 (by decide)
  have y3 := hy 3 (by decide); have y7 := hy 7 (by decide)
  funext j
  fin_cases j <;> simp [zorn, x4, x5, x6, x7, y1, y2, y3, y7]

/-- On `⟨e₀,e₁,e₂,e₆⟩`, left multiplication by the partner of a vector-block covector only has
a sixth coordinate. -/
theorem zorn_partner_uOne {ζ x : Vec 8 F} (hζ : ζ ∈ (sttVectorCoBlock : Submodule F (Vec 8 F)))
    (hx : x ∈ (sttUOne : Submodule F (Vec 8 F))) :
    zorn (zornConjugate (polarDualCoordinates ζ)) x =
      Pi.single 6 (zorn (zornConjugate (polarDualCoordinates ζ)) x 6) := by
  have z0 := hζ 0 (by decide); have z1 := hζ 1 (by decide)
  have z2 := hζ 2 (by decide); have z6 := hζ 6 (by decide)
  have x3 := hx 3 (by decide); have x4 := hx 4 (by decide)
  have x5 := hx 5 (by decide); have x7 := hx 7 (by decide)
  funext j
  fin_cases j <;> simp [zorn, zornConjugate, polarDualCoordinates, z0, z1, z2, z6, x3, x4, x5, x7]

/-- A linear condition cuts a subspace by at most one dimension. -/
theorem finrank_inf_ker_ge (U : Submodule F (Vec 8 F)) (φ : Vec 8 F →ₗ[F] F) :
    finrank F U ≤ finrank F (U ⊓ LinearMap.ker φ : Submodule F (Vec 8 F)) + 1 := by
  let ψ := φ.domRestrict U
  have h := ψ.finrank_range_add_finrank_ker
  have hr : finrank F (LinearMap.range ψ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    simpa using this
  have hk : finrank F (LinearMap.ker ψ) ≤ finrank F (U ⊓ LinearMap.ker φ : Submodule F (Vec 8 F)) := by
    have : (LinearMap.ker ψ).map U.subtype ≤ U ⊓ LinearMap.ker φ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    have h2 := Submodule.finrank_mono this
    rwa [Submodule.finrank_map_subtype_eq] at h2
  omega

/-- Two subspaces of dimension at least three inside a subspace of dimension at most four meet
in dimension at least two. -/
theorem finrank_inf_ge_two {U H M : Submodule F (Vec 8 F)} (hU : 3 ≤ finrank F U)
    (hH : 3 ≤ finrank F H) (hUM : U ≤ M) (hHM : H ≤ M) (hM : finrank F M ≤ 4) :
    2 ≤ finrank F (U ⊓ H : Submodule F (Vec 8 F)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U H
  have h2 := Submodule.finrank_mono (sup_le hUM hHM)
  omega

theorem stt_canonical_of_uTwo {x : Vec 8 F} (hx : x ∈ (sttUTwo : Submodule F (Vec 8 F)))
    (h3 : x 3 = 0) : x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) :=
  (mem_canonicalSingularThreeSpace x).mpr ⟨h3, hx 4 (by decide), hx 5 (by decide),
    hx 6 (by decide), hx 7 (by decide)⟩

theorem stt_canonical_of_uOne {x : Vec 8 F} (hx : x ∈ (sttUOne : Submodule F (Vec 8 F)))
    (h6 : x 6 = 0) : x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) :=
  (mem_canonicalSingularThreeSpace x).mpr ⟨hx 3 (by decide), hx 4 (by decide), hx 5 (by decide),
    h6, hx 7 (by decide)⟩

/-- A two-dimensional subspace of the canonical space killed by at least four of at most eleven
active labels is impossible. -/
theorem stt_canonical_plane_killed [Infinite F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (h11 : (canonicalLocal d).card ≤ 11) (A : Finset (Fin r)) (hA : A ⊆ canonicalLocal d)
    (hA4 : 4 ≤ A.card) (S : Submodule F (Vec 8 F))
    (hS : S ≤ canonicalSingularThreeSpace) (hS2 : 2 ≤ finrank F S) (hSA : S ≤ labelKernel d.a A) :
    False := by
  classical
  have h8 := zorn_two_subspace_support_lower d S hS2
  have hsub : subspaceSupport d.a S ⊆ canonicalLocal d \ A := by
    intro t ht
    obtain ⟨x, hx, hne⟩ := (mem_subspaceSupport _ _ _).mp ht
    refine Finset.mem_sdiff.mpr ⟨(mem_subspaceSupport _ _ _).mpr ⟨x, hS hx, hne⟩, fun htA => ?_⟩
    exact hne ((mem_labelKernel _ _ _).mp (hSA hx) t htA)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hA] at hc
  omega

/-- The kernel intersection obstruction. -/
theorem stt_kernel_intersection_obstruction [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (h11 : (canonicalLocal d).card ≤ 11)
    (A : Finset (Fin r)) (hA : A ⊆ canonicalLocal d) (hA4 : 4 ≤ A.card)
    {y ζ : Vec 8 F} (hy : y ∈ (sttScalarBlock : Submodule F (Vec 8 F))) (hy0 : y ≠ 0)
    (hζ : ζ ∈ (sttVectorCoBlock : Submodule F (Vec 8 F))) (hζ0 : ζ ≠ 0)
    (U : Submodule F (Vec 8 F)) (hU3 : 3 ≤ finrank F U) (hUA : U ≤ labelKernel d.a A)
    (hUy : ∀ x ∈ U, zorn x y = 0)
    (hUζ : ∀ x ∈ U, zorn (zornConjugate (polarDualCoordinates ζ)) x = 0) : False := by
  set c := zornConjugate (polarDualCoordinates ζ) with hc
  have hc0 : c ≠ 0 := stt_output_ne_zero hζ0
  have hcn : zornNorm c = 0 := stt_output_null ζ (vectorCoBlock_null hζ)
  -- the three-dimensional pieces in the two kernels
  let Hy : Submodule F (Vec 8 F) := sttUTwo ⊓ LinearMap.ker ((LinearMap.proj 0).comp (sttZornRight y))
  let Hζ : Submodule F (Vec 8 F) := sttUOne ⊓ LinearMap.ker ((LinearMap.proj 6).comp (zornLeft c))
  have hU4 : finrank F (sttUTwo : Submodule F (Vec 8 F)) = 4 := by
    rw [finrank_sttCoordKernel]; rfl
  have hU1 : finrank F (sttUOne : Submodule F (Vec 8 F)) = 4 := by
    rw [finrank_sttCoordKernel]; rfl
  have hHy3 : 3 ≤ finrank F Hy := by
    have := finrank_inf_ker_ge (sttUTwo (F := F)) ((LinearMap.proj 0).comp (sttZornRight y))
    dsimp only [Hy]; omega
  have hHζ3 : 3 ≤ finrank F Hζ := by
    have := finrank_inf_ker_ge (sttUOne (F := F)) ((LinearMap.proj 6).comp (zornLeft c))
    dsimp only [Hζ]; omega
  have hHyK : Hy ≤ LinearMap.ker (sttZornRight y) := by
    rintro x ⟨hx2, hx0⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx0 ⊢
    change zorn x y = 0
    rw [zorn_uTwo_scalarBlock hx2 hy]
    change zorn x y 0 = 0 at hx0
    rw [hx0]; simp
  have hHζK : Hζ ≤ LinearMap.ker (zornLeft c) := by
    rintro x ⟨hx1, hx6⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx6 ⊢
    change zorn c x = 0
    rw [hc, zorn_partner_uOne hζ hx1]
    change zorn c x 6 = 0 at hx6
    rw [← hc, hx6]; simp
  have hUK : U ≤ LinearMap.ker (sttZornRight y) := fun x hx => hUy x hx
  have hUKc : U ≤ LinearMap.ker (zornLeft c) := fun x hx => hUζ x hx
  have hIy := finrank_inf_ge_two hU3 hHy3 hUK hHyK (finrank_ker_zornRight_le hy0 (scalarBlock_null hy))
  have hIζ := finrank_inf_ge_two hU3 hHζ3 hUKc hHζK (le_of_eq (zornLeft_ker_finrank_null hc0 hcn))
  -- either a plane of the canonical space is killed, or a nonnull vector lies in a null kernel
  by_cases hy3 : ∀ x ∈ (U ⊓ Hy : Submodule F (Vec 8 F)), x 3 = 0
  · exact stt_canonical_plane_killed d h11 A hA hA4 (U ⊓ Hy)
      (fun x hx => stt_canonical_of_uTwo hx.2.1 (hy3 x hx)) hIy (fun x hx => hUA hx.1)
  by_cases hζ6 : ∀ x ∈ (U ⊓ Hζ : Submodule F (Vec 8 F)), x 6 = 0
  · exact stt_canonical_plane_killed d h11 A hA hA4 (U ⊓ Hζ)
      (fun x hx => stt_canonical_of_uOne hx.2.1 (hζ6 x hx)) hIζ (fun x hx => hUA hx.1)
  push Not at hy3 hζ6
  obtain ⟨u2, hu2, h3⟩ := hy3
  obtain ⟨u1, hu1, h6⟩ := hζ6
  have hsum : u1 + u2 ∈ LinearMap.ker (zornLeft c) := hUKc (U.add_mem hu1.1 hu2.1)
  have hTS := zornLeft_ker_totallySingular hc0 hcn (u1 + u2) hsum
  have a3 := hu1.2.1 3 (by decide); have a4 := hu1.2.1 4 (by decide)
  have a5 := hu1.2.1 5 (by decide); have a7 := hu1.2.1 7 (by decide)
  have b4 := hu2.2.1 4 (by decide); have b5 := hu2.2.1 5 (by decide)
  have b6 := hu2.2.1 6 (by decide); have b7 := hu2.2.1 7 (by decide)
  simp only [zornNorm, Pi.add_apply, a3, a4, a5, a7, b4, b5, b6, b7] at hTS
  apply mul_ne_zero h3 h6
  linear_combination -hTS

end OctonionRank
