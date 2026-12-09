import OctonionRank.LowerBound.RegularQuaternion

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def zornBlockCoordinates : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F where
  toFun v := ![v.1 0, v.1 1, v.1 2, v.1 3, v.2 1, v.2 2, v.2 3, v.2 0]
  invFun v := (![v 0, v 1, v 2, v 3], ![v 7, v 4, v 5, v 6])
  left_inv v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl
  map_smul' s v := by funext i; fin_cases i <;> rfl

def zornSpinOffDiagonalTop (z : Vec 8 F) : Vec 4 F →ₗ[F] Vec 4 F :=
  (LinearMap.fst F _ _).comp (zornBlockCoordinates.symm.toLinearMap.comp
    ((zornLeft z).comp (zornBlockCoordinates.toLinearMap.comp (LinearMap.inr F _ _))))

def zornSpinOffDiagonalBottom (z : Vec 8 F) : Vec 4 F →ₗ[F] Vec 4 F :=
  (LinearMap.snd F _ _).comp (zornBlockCoordinates.symm.toLinearMap.comp
    ((zornLeft z).comp (zornBlockCoordinates.toLinearMap.comp (LinearMap.inl F _ _))))

theorem zorn_spin_offDiagonal (z : Vec 8 F) (h0 : z 0 = 0) (h7 : z 7 = 0)
    (u v : Vec 4 F) :
    zorn z (zornBlockCoordinates (u,v)) =
      zornBlockCoordinates (zornSpinOffDiagonalTop z v, zornSpinOffDiagonalBottom z u) := by
  funext i
  fin_cases i <;>
    simp [zornSpinOffDiagonalTop, zornSpinOffDiagonalBottom, zornBlockCoordinates, zornLeft, zorn,
      h0, h7]

theorem zorn_spin_top_idempotent (u v : Vec 4 F) :
    zorn (Pi.single 0 1) (zornBlockCoordinates (u,v)) = zornBlockCoordinates (u,0) := by
  funext i
  fin_cases i <;> simp [zornBlockCoordinates, zorn]

theorem zorn_spin_bottom_idempotent (u v : Vec 4 F) :
    zorn (Pi.single 7 1) (zornBlockCoordinates (u,v)) = zornBlockCoordinates (0,v) := by
  funext i
  fin_cases i <;> simp [zornBlockCoordinates, zorn]

theorem zorn_standard_spinpencil [CharP F 2]
    (z : Vec 8 F) (h0 : z 0 = 0) (h7 : z 7 = 0) (hzq : zornNorm z = 1) :
    ∃ e : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F, ∀ (s t r : F) (u v : Vec 4 F),
      zorn (s • (Pi.single 0 1 : Vec 8 F) + t • (Pi.single 7 1 : Vec 8 F) + r • z)
        (e (u,v)) = e (s • u + r • v, r • u + t • v) := by
  have hNeg (a : F) : -a = a := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← two_mul, hTwo, zero_mul]
  have hConj : zornConjugate z = z := by
    funext i
    fin_cases i <;> simp [zornConjugate, h0, h7, hNeg]
  let A := zornSpinOffDiagonalTop z
  let B := zornSpinOffDiagonalBottom z
  have hSquare (w : Vec 8 F) : zorn z (zorn z w) = w := by
    simpa [hConj, hzq] using zorn_left_conjugate z w
  have hInvol (u v : Vec 4 F) : (A (B u), B (A v)) = (u,v) := by
    apply zornBlockCoordinates.injective
    have h := hSquare (zornBlockCoordinates (u,v))
    rw [zorn_spin_offDiagonal z h0 h7, zorn_spin_offDiagonal z h0 h7] at h
    exact h
  have hAB (u : Vec 4 F) : A (B u) = u := congrArg Prod.fst (hInvol u 0)
  have hBA (v : Vec 4 F) : B (A v) = v := congrArg Prod.snd (hInvol 0 v)
  let H : Vec 4 F ≃ₗ[F] Vec 4 F := LinearEquiv.ofLinearMap B A
    (by apply LinearMap.ext; exact hBA) (by apply LinearMap.ext; exact hAB)
  let e := ((LinearEquiv.refl F (Vec 4 F)).prodCongr H).trans zornBlockCoordinates
  refine ⟨e, fun s t r u v => ?_⟩
  change zorn (s • (Pi.single 0 1 : Vec 8 F) + t • (Pi.single 7 1 : Vec 8 F) + r • z)
    (zornBlockCoordinates (u,B v)) = zornBlockCoordinates (s • u + r • v,B (r • u + t • v))
  rw [zorn_add_left, zorn_add_left, zorn_smul_left, zorn_smul_left, zorn_smul_left,
    zorn_spin_top_idempotent, zorn_spin_bottom_idempotent, zorn_spin_offDiagonal z h0 h7]
  change s • zornBlockCoordinates (u,0) + t • zornBlockCoordinates (0,B v) +
    r • zornBlockCoordinates (A (B v), B u) = _
  rw [hAB, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  apply Prod.ext <;> simp [map_add, map_smul, add_comm]

theorem zorn_spinpencil [CharP F 2] [IsAlgClosed F]
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) :
    ∃ e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F, ∀ (s t r : F) (u v : Vec 4 F),
      zorn (s • p + t • q + r • z) (e (u,v)) = f (s • u + r • v, r • u + t • v) := by
  let W : Submodule F (Vec 8 F) := ⊤
  have hW : ZornPolarRegular W := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  let U := pairOrthogonal W p q
  have hReg : ZornPolarRegular U :=
    pairOrthogonal_regular hW Submodule.mem_top Submodule.mem_top hp hq hpq
  have hDim : finrank F U + 2 = 8 := by
    have h := pairOrthogonal_finrank W Submodule.mem_top Submodule.mem_top hp hq hpq
    simpa [W, finrank_top, Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨p', hp', q', hq', hp'q, hq'q, hp'q'⟩ := zorn_exists_hyperbolic_pair hReg (by omega)
  let Q : ZornQuadFrame F := ⟨p, q, p', q', hp, hq, hp'q, hq'q, hpq, hp'q', hp'.2, hq'.2⟩
  obtain ⟨g, hgp, hgq, _, _, hNorm⟩ := zorn_isometric_first_autotopy_maps_quad_frame zornStandardQuadFrame Q
  change g.first (Pi.single 0 1) = p at hgp
  change g.first (Pi.single 7 1) = q at hgq
  let z₀ := g.first.symm z
  have hgz : g.first z₀ = z := g.first.apply_symm_apply z
  have hp_ (a b : Vec 8 F) : zornPolar (g.first a) (g.first b) = zornPolar a b := by
    rw [← zornNorm_polar, ← map_add, hNorm, hNorm, hNorm, zornNorm_polar]
  have h0 : z₀ 0 = 0 := by
    have h := hp_ (Pi.single 7 1) z₀
    rw [hgq, hgz, hqz] at h
    simpa [zornPolar] using h.symm
  have h7 : z₀ 7 = 0 := by
    have h := hp_ (Pi.single 0 1) z₀
    rw [hgp, hgz, hpz] at h
    simpa [zornPolar] using h.symm
  have hz₀ : zornNorm z₀ = 1 := by rw [← hNorm z₀, hgz, hz]
  obtain ⟨e, he⟩ := zorn_standard_spinpencil z₀ h0 h7 hz₀
  refine ⟨e.trans g.second, e.trans g.output, fun s t r u v => ?_⟩
  change zorn (s • p + t • q + r • z) (g.second (e (u,v))) =
    g.output (e (s • u + r • v, r • u + t • v))
  rw [← hgp, ← hgq, ← hgz, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add,
    g.law, he]

private theorem axes_not_both_scalar_multiples {V : Type*}
    [AddCommGroup V] [Module F V] {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (w : V × V) (s t : F) (hs : s • w = (u,0)) (ht : t • w = (0,v)) : False := by
  have ht' : t ≠ 0 := by
    intro he
    apply hv
    simpa [he] using (congrArg Prod.snd ht).symm
  have h₁ : t • w.1 = 0 := congrArg Prod.fst ht
  have hw : w.1 = 0 := (smul_eq_zero.mp h₁).resolve_left ht'
  apply hu
  have he : s • w.1 = u := congrArg Prod.fst hs
  rwa [hw,smul_zero,eq_comm] at he

theorem zorn_spin_right_contractions_not_on_one_line [CharP F 2] [IsAlgClosed F]
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) {y : Vec 8 F} (hy : y ≠ 0) (w : Vec 8 F)
    (a b c : F) (hP : zorn p y = a • w) (hQ : zorn q y = b • w) (hZ : zorn z y = c • w) :
    False := by
  obtain ⟨e,f,h⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  obtain ⟨⟨u,v⟩, rfl⟩ := e.surjective y
  have hy' : (u,v) ≠ 0 := by
    intro he
    exact hy (by rw [he,map_zero])
  let k := f.symm w
  have hP' : a • k = (u,0) := by
    apply f.injective
    rw [map_smul, f.apply_symm_apply, ← hP]
    simpa using h 1 0 0 u v
  have hQ' : b • k = (0,v) := by
    apply f.injective
    rw [map_smul, f.apply_symm_apply, ← hQ]
    simpa using h 0 1 0 u v
  have hZ' : c • k = (v,u) := by
    apply f.injective
    rw [map_smul, f.apply_symm_apply, ← hZ]
    simpa using h 0 0 1 u v
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => hy' (Prod.ext hu hv)
    rw [hu] at hZ'
    exact axes_not_both_scalar_multiples hv hv k c b hZ' hQ'
  by_cases hv : v = 0
  · rw [hv] at hZ'
    exact axes_not_both_scalar_multiples hu hu k a c hP' hZ'
  · exact axes_not_both_scalar_multiples hu hv k a b hP' hQ'

theorem zorn_spin_output_contractions_not_on_one_line [CharP F 2] [IsAlgClosed F]
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) (γ β : Module.Dual F (Vec 8 F)) (hγ : γ ≠ 0)
    (a b c : F) (hP : γ.comp (zornLeft p) = a • β) (hQ : γ.comp (zornLeft q) = b • β)
    (hZ : γ.comp (zornLeft z) = c • β) :
    False := by
  obtain ⟨e,f,h⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  let g := γ.comp f.toLinearMap
  let e₁ := LinearMap.inl F (Vec 4 F) (Vec 4 F)
  let e₂ := LinearMap.inr F (Vec 4 F) (Vec 4 F)
  let u := g.comp e₁
  let v := g.comp e₂
  let k := (β.comp (e.toLinearMap.comp e₁), β.comp (e.toLinearMap.comp e₂))
  have hγ' : (u,v) ≠ 0 := by
    intro h0
    apply hγ
    apply LinearMap.ext
    intro y
    obtain ⟨⟨x,w⟩, rfl⟩ := f.surjective y
    have he : f (x,w) = f (x,0) + f (0,w) := by
      rw [← map_add]
      congr 1
      simp
    rw [he,map_add]
    change u x + v w = 0
    have hu : u = 0 := congrArg Prod.fst h0
    have hv : v = 0 := congrArg Prod.snd h0
    simp [hu,hv]
  have hPe (x y : Vec 4 F) : zorn p (e (x,y)) = f (x,0) := by simpa using h 1 0 0 x y
  have hQe (x y : Vec 4 F) : zorn q (e (x,y)) = f (0,y) := by simpa using h 0 1 0 x y
  have hZe (x y : Vec 4 F) : zorn z (e (x,y)) = f (y,x) := by simpa using h 0 0 1 x y
  have h00 : ((0,0) : Vec 4 F × Vec 4 F) = 0 := rfl
  have hP' : a • k = (u,0) := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro x
    · have h₁ := LinearMap.congr_fun hP (e (x,0))
      change γ (zorn p (e (x,0))) = a * β (e (x,0)) at h₁
      rw [hPe] at h₁
      exact h₁.symm
    · have h₁ := LinearMap.congr_fun hP (e (0,x))
      change γ (zorn p (e (0,x))) = a * β (e (0,x)) at h₁
      rw [hPe,h00,map_zero,map_zero] at h₁
      exact h₁.symm
  have hQ' : b • k = (0,v) := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro x
    · have h₁ := LinearMap.congr_fun hQ (e (x,0))
      change γ (zorn q (e (x,0))) = b * β (e (x,0)) at h₁
      rw [hQe,h00,map_zero,map_zero] at h₁
      exact h₁.symm
    · have h₁ := LinearMap.congr_fun hQ (e (0,x))
      change γ (zorn q (e (0,x))) = b * β (e (0,x)) at h₁
      rw [hQe] at h₁
      exact h₁.symm
  have hZ' : c • k = (v,u) := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro x
    · have h₁ := LinearMap.congr_fun hZ (e (x,0))
      change γ (zorn z (e (x,0))) = c * β (e (x,0)) at h₁
      rw [hZe] at h₁
      exact h₁.symm
    · have h₁ := LinearMap.congr_fun hZ (e (0,x))
      change γ (zorn z (e (0,x))) = c * β (e (0,x)) at h₁
      rw [hZe] at h₁
      exact h₁.symm
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => hγ' (Prod.ext hu hv)
    rw [hu] at hZ'
    exact axes_not_both_scalar_multiples hv hv k c b hZ' hQ'
  by_cases hv : v = 0
  · rw [hv] at hZ'
    exact axes_not_both_scalar_multiples hu hu k a c hP' hZ'
  · exact axes_not_both_scalar_multiples hu hv k a b hP' hQ'

end OctonionRank
