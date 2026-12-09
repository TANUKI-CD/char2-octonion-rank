import OctonionRank.LowerBound.FiveCircuitExclusion
import OctonionRank.LowerBound.NullPencilGeometry

/-! Products of a five-circuit annihilator with a two-dimensional common right kernel.

Let `W` be the annihilator of a dependent five-label set, with a radical vector `r` of nonzero
norm, and let `P ≤ W` be a totally singular pencil. If `y₁, y₂` are independent vectors killed
on the left by `P`, then `W y₁ + W y₂` has dimension four. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The composition law polarized in both arguments. -/
theorem zorn_polar_products (x y x' y' : Vec 8 F) :
    zornPolar (zorn x y) (zorn x' y') + zornPolar (zorn x y') (zorn x' y) =
      zornPolar x x' * zornPolar y y' := by
  simp [zorn, zornPolar]
  ring

/-- Rank-nullity for the image of a subspace. -/
theorem fivePencil_finrank_map_add_inf_ker (f : Vec 8 F →ₗ[F] Vec 8 F)
    (N : Submodule F (Vec 8 F)) :
    finrank F (N.map f) + finrank F ↥(N ⊓ LinearMap.ker f) = finrank F N := by
  have h := (f.domRestrict N).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have hk : (LinearMap.ker (f.domRestrict N)).map N.subtype = N ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  have h2 := Submodule.finrank_map_subtype_eq N (LinearMap.ker (f.domRestrict N))
  rw [hk] at h2
  omega

/-- A two-dimensional space contains two independent vectors. -/
theorem fivePencil_exists_independent_pair {Y : Submodule F (Vec 8 F)} (hY : finrank F Y = 2) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∀ α β : F, α • y₁ + β • y₂ = 0 → α = 0 ∧ β = 0 := by
  have hne : Y ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hY
    omega
  obtain ⟨y₁, hy₁, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hBig : ¬ Y ≤ Submodule.span F {y₁} := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [finrank_span_singleton hy₁0, hY] at hh
    omega
  obtain ⟨y₂, hy₂, hy₂n⟩ := IsConcreteLE.not_le_iff_exists.mp hBig
  refine ⟨y₁, hy₁, y₂, hy₂, fun α β h => ?_⟩
  have hβ : β = 0 := by
    by_contra hβ
    apply hy₂n
    have : y₂ = (-(β⁻¹ * α)) • y₁ := by
      have h' : β • y₂ = -(α • y₁) := eq_neg_of_add_eq_zero_right h
      calc y₂ = β⁻¹ • (β • y₂) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        _ = _ := by rw [h', smul_neg, smul_smul, neg_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₁)
  subst hβ
  rw [zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right hy₁0, rfl⟩

/-- If `P` kills `y₁, y₂` on the left and `u' y₁ + v' y₂ = 0`, then `u'` and `v'` are
polar-orthogonal to `P`. -/
theorem fivePencil_pair_orthogonal {P : Submodule F (Vec 8 F)} {y₁ y₂ u' v' : Vec 8 F}
    (hy : ∀ p ∈ P, zorn p y₁ = 0 ∧ zorn p y₂ = 0)
    (hind : ∀ α β : F, α • y₁ + β • y₂ = 0 → α = 0 ∧ β = 0)
    (h : zorn u' y₁ + zorn v' y₂ = 0) {p : Vec 8 F} (hp : p ∈ P) :
    zornPolar u' p = 0 ∧ zornPolar v' p = 0 := by
  have hk (x y : Vec 8 F) (hpy : zorn p y = 0) (w : Vec 8 F) :
      zornPolar (zorn x y) (zorn p w) = zornPolar x p * zornPolar y w := by
    have h0 : zornPolar (zorn x w) 0 = 0 := by simp [zornPolar]
    have := zorn_polar_products x y p w
    rw [hpy, h0, add_zero] at this
    exact this
  have hz : zornPolar u' p • y₁ + zornPolar v' p • y₂ = 0 := by
    apply zornPolarForm_nondegenerate.1
    intro w
    change zornPolar (zornPolar u' p • y₁ + zornPolar v' p • y₂) w = 0
    rw [zornPolar_add_left, zornPolar_smul_left, zornPolar_smul_left,
      ← hk u' y₁ (hy p hp).1 w, ← hk v' y₂ (hy p hp).2 w, ← zornPolar_add_left, h]
    simp [zornPolar]
  exact hind _ _ hz

/-- The polar orthogonal of a subspace. -/
def fivePencilPerp (P : Submodule F (Vec 8 F)) : Submodule F (Vec 8 F) where
  carrier := {x | ∀ p ∈ P, zornPolar x p = 0}
  add_mem' {x y} hx hy p hp := by rw [zornPolar_add_left, hx p hp, hy p hp, add_zero]
  zero_mem' p _ := by simp [zornPolar]
  smul_mem' c x hx p hp := by rw [zornPolar_smul_left, hx p hp, mul_zero]

theorem mem_fivePencilPerp (P : Submodule F (Vec 8 F)) (x : Vec 8 F) :
    x ∈ fivePencilPerp P ↔ ∀ p ∈ P, zornPolar x p = 0 := Iff.rfl

namespace FiveFrame


variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- With a radical vector `r` of nonzero norm, the vectors of `W` polar-orthogonal to a totally
singular pencil `P ≤ W` are exactly `P ⊕ F r`. -/
theorem perp_pencil_decomp (fr : FiveFrame d E u v) {r : Vec 8 F}
    (hr : r ∈ pairOrthogonal (labelKernel d.a E) u v) (hrN : zornNorm r ≠ 0)
    {P : Submodule F (Vec 8 F)} (hP2 : finrank F P = 2) (hPS : TotallySingular P)
    (hPW : P ≤ labelKernel d.a E) {w : Vec 8 F} (hw : w ∈ labelKernel d.a E)
    (hwP : w ∈ fivePencilPerp P) : ∃ p ∈ P, ∃ α : F, w = p + α • r := by
  set W := labelKernel d.a E
  set A := W ⊓ fivePencilPerp P
  have hrP : r ∉ P := fun h => hrN (hPS r h)
  have hBA : P ⊔ Submodule.span F {r} ≤ A := by
    apply sup_le
    · intro p hp
      exact ⟨hPW hp, fun p' hp' => zornPolar_eq_zero_of_totallySingular hPS hp hp'⟩
    · rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨hr.1, fun p hp => fr.rad r hr p (hPW hp)⟩
  have hB : finrank F ↥(P ⊔ Submodule.span F {r}) = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span F {r})
    have hr0 : r ≠ 0 := fun h0 => hrN (by rw [h0]; simp [zornNorm])
    have hInf : P ⊓ Submodule.span F {r} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxP, hxr⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxr
      rw [Submodule.mem_bot]
      by_contra hc
      have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0, zero_smul])
      apply hrP
      have := P.smul_mem c⁻¹ hxP
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    rw [hInf, finrank_bot, finrank_span_singleton hr0, hP2] at h
    omega
  have hA : finrank F A ≤ 3 := by
    have hlt : A < W := by
      apply inf_lt_left.mpr
      intro hWP
      have hPR : P ≤ pairOrthogonal W u v := fun p hp =>
        (mem_pairOrthogonal _ _ _ _).mpr ⟨hPW hp, hWP fr.hu p hp, hWP fr.hv p hp⟩
      have hEq := Submodule.eq_of_le_of_finrank_le hPR (by rw [fr.rad2, hP2])
      exact hrP (hEq ▸ hr)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [fr.dim] at this
    omega
  have hEq := Submodule.eq_of_le_of_finrank_le hBA (by omega)
  have hwA : w ∈ P ⊔ Submodule.span F {r} := hEq ▸ (⟨hw, hwP⟩ : w ∈ A)
  obtain ⟨p, hp, s, hs, rfl⟩ := Submodule.mem_sup.mp hwA
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨p, hp, α, rfl⟩

/-- The key cancellation: `u' y₁ + v' y₂ = 0` with `u', v' ∈ W` forces `u', v' ∈ P`. -/
theorem pencil_products_cancel (fr : FiveFrame d E u v) {r : Vec 8 F}
    (hr : r ∈ pairOrthogonal (labelKernel d.a E) u v) (hrN : zornNorm r ≠ 0)
    {P : Submodule F (Vec 8 F)} (hP2 : finrank F P = 2) (hPS : TotallySingular P)
    (hPW : P ≤ labelKernel d.a E) {y₁ y₂ : Vec 8 F}
    (hy : ∀ p ∈ P, zorn p y₁ = 0 ∧ zorn p y₂ = 0)
    (hind : ∀ α β : F, α • y₁ + β • y₂ = 0 → α = 0 ∧ β = 0)
    {u' v' : Vec 8 F} (hu' : u' ∈ labelKernel d.a E) (hv' : v' ∈ labelKernel d.a E)
    (h : zorn u' y₁ + zorn v' y₂ = 0) : u' ∈ P ∧ v' ∈ P := by
  have hperp := fun p hp => fivePencil_pair_orthogonal hy hind h (p := p) hp
  obtain ⟨p, hp, α, rfl⟩ := fr.perp_pencil_decomp hr hrN hP2 hPS hPW hu' (fun q hq => (hperp q hq).1)
  obtain ⟨p', hp', β, rfl⟩ := fr.perp_pencil_decomp hr hrN hP2 hPS hPW hv' (fun q hq => (hperp q hq).2)
  have hzr : zorn r (α • y₁ + β • y₂) = 0 := by
    rw [zorn_add_left, zorn_add_left, (hy p hp).1, (hy p' hp').2, zero_add, zero_add,
      zorn_smul_left, zorn_smul_left] at h
    rw [zorn_add_right, zorn_smul_right, zorn_smul_right]
    exact h
  have hN : zornNorm r • (α • y₁ + β • y₂) = 0 := by
    rw [← zorn_conjugate_left r, hzr, zorn_zero_right]
  obtain ⟨hα, hβ⟩ := hind α β ((smul_eq_zero.mp hN).resolve_left hrN)
  subst hα hβ
  simp only [zero_smul, add_zero]
  exact ⟨hp, hp'⟩

/-- `W y₁ + W y₂` is four-dimensional. -/
theorem pencil_products_finrank (fr : FiveFrame d E u v) {r : Vec 8 F}
    (hr : r ∈ pairOrthogonal (labelKernel d.a E) u v) (hrN : zornNorm r ≠ 0)
    {P : Submodule F (Vec 8 F)} (hP2 : finrank F P = 2) (hPS : TotallySingular P)
    (hPW : P ≤ labelKernel d.a E) {y₁ y₂ : Vec 8 F}
    (hy : ∀ p ∈ P, zorn p y₁ = 0 ∧ zorn p y₂ = 0)
    (hind : ∀ α β : F, α • y₁ + β • y₂ = 0 → α = 0 ∧ β = 0) :
    finrank F ↥((labelKernel d.a E).map (zornRight y₁) ⊔
      (labelKernel d.a E).map (zornRight y₂)) = 4 := by
  set W := labelKernel d.a E
  have hcancel := fun {u' v' : Vec 8 F} (hu' : u' ∈ W) (hv' : v' ∈ W) h =>
    fr.pencil_products_cancel hr hrN hP2 hPS hPW hy hind hu' hv' h
  have hz0 (y : Vec 8 F) : zorn 0 y = 0 := (zornRight y).map_zero
  have hDim (y : Vec 8 F) (hyP : ∀ p ∈ P, zorn p y = 0)
      (hc : ∀ x ∈ W, zorn x y = 0 → x ∈ P) : finrank F ↥(W.map (zornRight y)) = 2 := by
    have hK : W ⊓ LinearMap.ker (zornRight y) = P := by
      apply le_antisymm
      · rintro x ⟨hx, hxk⟩
        exact hc x hx hxk
      · intro p hp
        exact ⟨hPW hp, hyP p hp⟩
    have h := fivePencil_finrank_map_add_inf_ker (zornRight y) W
    rw [hK, hP2, fr.dim] at h
    omega
  have h1 : finrank F ↥(W.map (zornRight y₁)) = 2 :=
    hDim y₁ (fun p hp => (hy p hp).1) fun x hx hxk =>
      (hcancel hx W.zero_mem (by rw [hxk, hz0, add_zero])).1
  have h2 : finrank F ↥(W.map (zornRight y₂)) = 2 :=
    hDim y₂ (fun p hp => (hy p hp).2) fun x hx hxk =>
      (hcancel W.zero_mem hx (by rw [hxk, hz0, add_zero])).2
  have hInf : W.map (zornRight y₁) ⊓ W.map (zornRight y₂) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨x, hx, rfl⟩, ⟨x', hx', hzx⟩⟩
    change zorn x' y₂ = zorn x y₁ at hzx
    have h : zorn x y₁ + zorn (-x') y₂ = 0 := by
      rw [show zorn (-x') y₂ = -zorn x' y₂ from (zornRight y₂).map_neg x', hzx, add_neg_cancel]
    rw [Submodule.mem_bot]
    change zorn x y₁ = 0
    exact (hy x (hcancel hx (W.neg_mem hx') h).1).1
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W.map (zornRight y₁)) (W.map (zornRight y₂))
  rw [hInf, finrank_bot, h1, h2] at h
  omega

end FiveFrame

end OctonionRank
