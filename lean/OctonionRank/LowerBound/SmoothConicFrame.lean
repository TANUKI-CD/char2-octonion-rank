import OctonionRank.LowerBound.SpinFrame
import OctonionRank.LowerBound.TangentRestriction
import OctonionRank.Reductions.SliceSupport

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2]

def zornConicParameter (p q z : Vec 8 F) : Option F → Vec 8 F
  | none => p
  | some t => t ^ 2 • p + q + t • z

omit [CharP F 2] in
theorem zorn_smooth_frame_norm (p q z : Vec 8 F)
    (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (a b c : F) :
    zornNorm (a • p + b • q + c • z) = a*b + c^2 := by
  simp only [zornNorm_add, zornNorm_smul, zornPolar_add_left, zornPolar_smul_left,
    zornPolar_smul_right, hp, hq, hz, hpq, hpz, hqz]
  ring

theorem zorn_smooth_frame_polar (p q z : Vec 8 F)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (a b c a' b' c' : F) :
    zornPolar (a • p + b • q + c • z) (a' • p + b' • q + c' • z) = a*b' + b*a' := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h (w : Vec 8 F) : zornPolar w w = 0 := by rw [zornPolar_self, hTwo, zero_mul]
  simp only [zornPolar_add_left, zornPolar_add_right, zornPolar_smul_left, zornPolar_smul_right,
    zornPolar_symm q p, zornPolar_symm z p, zornPolar_symm z q, h, hpq, hpz, hqz]
  ring

theorem zorn_conic_parameters_properties (p q z : Vec 8 F)
    (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1) :
    (∀ t, zornConicParameter p q z t ≠ 0 ∧ zornNorm (zornConicParameter p q z t) = 0 ∧
        zornPolar (zornConicParameter p q z t) z = 0) ∧
      ∀ t s, t ≠ s → zornPolar (zornConicParameter p q z t) (zornConicParameter p q z s) ≠ 0 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hzz : zornPolar z z = 0 := by rw [zornPolar_self, hTwo, zero_mul]
  have hp₀ : p ≠ 0 := by
    intro h
    simp [h, zornPolar] at hpq
  have hChart (t : F) : zornConicParameter p q z (some t) = t ^ 2 • p + (1 : F) • q + t • z := by
    simp [zornConicParameter]
  have hP (t : F) : zornPolar p (zornConicParameter p q z (some t)) = 1 := by
    have hpp : zornPolar p p = 0 := by rw [zornPolar_self, hTwo, zero_mul]
    rw [hChart, zornPolar_add_right, zornPolar_add_right, zornPolar_smul_right,
      zornPolar_smul_right, zornPolar_smul_right, hpq, hpz, hpp]
    simp
  constructor
  · intro t
    cases t with
    | none => exact ⟨hp₀,hp,hpz⟩
    | some t =>
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have he := hP t
        simp [h, zornPolar] at he
      · rw [hChart, zorn_smooth_frame_norm p q z hp hq hpq hpz hqz hz, mul_one,
          ← two_mul, hTwo, zero_mul]
      · rw [hChart, zornPolar_add_left, zornPolar_add_left, zornPolar_smul_left,
          zornPolar_smul_left, zornPolar_smul_left, hpz, hqz, hzz]
        simp
  · intro t s hts
    cases t with
    | none =>
      cases s with
      | none => exact (hts rfl).elim
      | some s => exact (hP s).symm ▸ one_ne_zero
    | some t =>
      cases s with
      | none =>
        rw [zornConicParameter, zornPolar_symm]
        exact (hP t).symm ▸ one_ne_zero
      | some s =>
        rw [hChart, hChart, zorn_smooth_frame_polar p q z hpq hpz hqz, mul_one, one_mul]
        have he : t ^ 2 + s ^ 2 = (t - s) ^ 2 := by
          calc
            t ^ 2 + s ^ 2 = (t - s) ^ 2 + (2 : F) * t * s := by ring
            _ = _ := by rw [hTwo, zero_mul, zero_mul, add_zero]
        rw [he]
        exact pow_ne_zero 2 (sub_ne_zero.mpr (fun h => hts (congrArg Option.some h)))

omit [CharP F 2] in
theorem activeLabels_scale_nonzero {m n k r : ℕ} {T : Tensor m n k F}
    (d : Decomposition T r) (s : F) (hs : s ≠ 0) (x : Vec m F) :
    activeLabels d (s • x) = activeLabels d x := by
  ext i
  rw [mem_activeLabels, mem_activeLabels]
  change dotLinear (d.a i) (s • x) ≠ 0 ↔ dotLinear (d.a i) x ≠ 0
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨hs,h⟩⟩

omit [CharP F 2] in
theorem zorn_exists_smooth_conic_frame [IsAlgClosed F]
    (W : Submodule F (Vec 8 F)) (hd : Module.finrank F W = 3)
    (hSmooth : ∀ x ∈ W, x ≠ 0 → zornNorm x = 0 → ∃ y ∈ W, zornPolar x y ≠ 0) :
    ∃ p q z, p ∈ W ∧ q ∈ W ∧ z ∈ W ∧ zornNorm p = 0 ∧ zornNorm q = 0 ∧
      zornNorm z = 1 ∧ zornPolar p q = 1 ∧ zornPolar p z = 0 ∧ zornPolar q z = 0 ∧
      ∀ x ∈ W, ∃ a b c : F, x = a • p + b • q + c • z := by
  obtain ⟨p,hp,hp0,hpn⟩ := zorn_exists_null_of_finrank_ge_two W (by omega)
  obtain ⟨q₀,hq₀,hpolar⟩ := hSmooth p hp hp0 hpn
  let q₁ := (zornPolar p q₀)⁻¹ • q₀
  have hq₁ : q₁ ∈ W := W.smul_mem _ hq₀
  have hpq₁ : zornPolar p q₁ = 1 := by
    change zornPolar p ((zornPolar p q₀)⁻¹ • q₀) = 1
    rw [zornPolar_smul_right, inv_mul_cancel₀ hpolar]
  let q := q₁ + (-zornNorm q₁) • p
  have hq : q ∈ W := W.add_mem hq₁ (W.smul_mem _ hp)
  have hqn : zornNorm q = 0 := by
    change zornNorm (q₁ + (-zornNorm q₁) • p) = 0
    rw [zornNorm_add, zornNorm_smul (-zornNorm q₁) p, zornPolar_smul_right,
      zornPolar_symm q₁ p, hpn, hpq₁]
    ring
  have hpq : zornPolar p q = 1 := by
    change zornPolar p (q₁ + (-zornNorm q₁) • p) = 1
    rw [zornPolar_add_right, zornPolar_smul_right (-zornNorm q₁) p p, zornPolar_self, hpn, hpq₁]
    ring
  let H := pairOrthogonal W p q
  have hH : Module.finrank F H = 1 := by
    have h := pairOrthogonal_finrank W hp hq hpn hqn hpq
    change Module.finrank F H + 2 = Module.finrank F W at h
    omega
  have hHne : H ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hH
    omega
  obtain ⟨z₀,hz₀,hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHne
  have hProj (x : Vec 8 F) (hx : x ∈ W) : pairOrthogonalProjection p q x ∈ H :=
    pairOrthogonalProjection_mem hp hq hx (by simp [zornPolar_self,hpn])
      (by simp [zornPolar_self,hqn]) hpq
  have hSpan₀ : Submodule.span F {z₀} = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hz₀)
    · rw [finrank_span_singleton hz₀0, hH]
  have hZn : zornNorm z₀ ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hn⟩ := hSmooth z₀ hz₀.1 hz₀0 hz
    have h := hProj x hx
    rw [← hSpan₀, Submodule.mem_span_singleton] at h
    obtain ⟨t,ht⟩ := h
    have hPolar := pairOrthogonalProjection_polar hz₀ (t := x)
    rw [← ht, zornPolar_smul_left, zornPolar_self, hz, mul_zero, mul_zero] at hPolar
    exact hn ((zornPolar_symm _ _).trans hPolar.symm)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (zornNorm z₀)⁻¹ (n := 2) (by decide)
  let z := t • z₀
  have hZH : z ∈ H := H.smul_mem _ hz₀
  have hZn1 : zornNorm z = 1 := by
    change zornNorm (t • z₀) = 1
    rw [zornNorm_smul, ht, inv_mul_cancel₀ hZn]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h,zornNorm] at hZn1
  have hSpan : Submodule.span F {z} = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hZH)
    · rw [finrank_span_singleton hz0, hH]
  refine ⟨p,q,z,hp,hq,hZH.1,hpn,hqn,hZn1,hpq,hZH.2.1,hZH.2.2, ?_⟩
  intro x hx
  have h := hProj x hx
  rw [← hSpan, Submodule.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨zornPolar q x, zornPolar p x, b, ?_⟩
  rw [hb, pairOrthogonalProjection, neg_smul, neg_smul]
  abel

theorem zorn_null_in_smooth_frame_is_scaled_parameter
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (a b c : F) (hNull : zornNorm (a • p + b • q + c • z) = 0)
    (hNonzero : a • p + b • q + c • z ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ ∃ t : Option F, a • p + b • q + c • z = s • zornConicParameter p q z t := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [zorn_smooth_frame_norm p q z hp hq hpq hpz hqz hz] at hNull
  by_cases hb : b = 0
  · have hc : c = 0 := by
      rw [hb, mul_zero, zero_add] at hNull
      exact (pow_eq_zero_iff (by decide)).mp hNull
    have ha : a ≠ 0 := by
      intro h
      exact hNonzero (by simp [h,hb,hc])
    exact ⟨a,ha,none,by simp [zornConicParameter,hb,hc]⟩
  · let t := c / b
    have hbt : b * t = c := mul_div_cancel₀ _ hb
    have hEq : a * b = c ^ 2 := by
      calc
        a * b = (a * b + c ^ 2) + c ^ 2 - (2 : F) * c ^ 2 := by ring
        _ = c ^ 2 := by rw [hNull,hTwo,zero_add,zero_mul,sub_zero]
    have hA : a = b * t^2 := by
      apply mul_right_cancel₀ hb
      rw [hEq, ← hbt]
      ring
    refine ⟨b,hb,some t, ?_⟩
    rw [zornConicParameter, smul_add, smul_add, smul_smul, smul_smul, hbt]
    have hAt : b * t ^ 2 = a := hA.symm
    rw [hAt]

/-- The derivative of the affine conic representative in either chart is
the third frame vector. Its multiplication sends the kernel of the null
slice into the image of that same slice. -/
theorem zorn_smooth_conic_derivative_in_image [IsAlgClosed F]
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (t : Option F) (y : Vec 8 F) (hy : zorn (zornConicParameter p q z t) y = 0) :
    zorn z y ∈ (zornLeft (zornConicParameter p q z t)).range := by
  obtain ⟨e,f,hSpin⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  obtain ⟨⟨u,v⟩, huv⟩ := e.surjective y
  have hZ : zorn z (e (u,v)) = f (v,u) := by simpa using hSpin 0 0 1 u v
  cases t with
  | none =>
    have hP (a b : Vec 4 F) : zorn p (e (a,b)) = f (a,0) := by simpa using hSpin 1 0 0 a b
    change zorn p y = 0 at hy
    rw [← huv, hP, ← map_zero f] at hy
    have hu : u = 0 := congrArg Prod.fst (f.injective hy)
    refine ⟨e (v,0), ?_⟩
    change zorn p (e (v,0)) = zorn z y
    rw [hP, ← huv,hZ,hu]
  | some t =>
    have hParam (a b : Vec 4 F) :
        zorn (zornConicParameter p q z (some t)) (e (a,b)) = f (t^2 • a + t • b, t • a + b) := by
      simpa [zornConicParameter] using hSpin (t^2) 1 t a b
    rw [← huv, hParam, ← map_zero f] at hy
    have hu : t • u + v = 0 := congrArg Prod.snd (f.injective hy)
    have hNeg (w : Vec 4 F) : -w = w := by
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      funext i
      change -(w i) = w i
      apply (eq_neg_of_add_eq_zero_left ?_).symm
      rw [← two_mul,hTwo,zero_mul]
    have hv : v = t • u := ((eq_neg_of_add_eq_zero_left hu).trans (hNeg _)).symm
    refine ⟨e (0,u), ?_⟩
    change zorn (zornConicParameter p q z (some t)) (e (0,u)) = zorn z y
    rw [hParam, ← huv,hZ,hv]
    simp

theorem zorn_smooth_three_contains_no_singular_plane [IsAlgClosed F]
    (W U : Submodule F (Vec 8 F)) (hW : Module.finrank F W = 3)
    (hSmooth : ∀ x ∈ W, x ≠ 0 → zornNorm x = 0 → ∃ y ∈ W, zornPolar x y ≠ 0)
    (hUW : U ≤ W) (hSing : TotallySingular U) :
    Module.finrank F U ≤ 1 := by
  obtain ⟨p,q,z,_,_,_,hp,hq,hz,hpq,hpz,hqz,hSpan⟩ :=
    zorn_exists_smooth_conic_frame W hW hSmooth
  have hParam := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).2
  by_contra! hU
  have hNontriv : U ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hU
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNontriv
  have hProper : ¬ U ≤ Submodule.span F {x} := by
    intro h
    have hd := Submodule.finrank_mono h
    rw [finrank_span_singleton hx0] at hd
    omega
  have hex : ∃ y ∈ U, y ∉ Submodule.span F {x} := by
    by_contra! hn
    exact hProper hn
  obtain ⟨y,hy,hyNot⟩ := hex
  have hy0 : y ≠ 0 := fun he => hyNot (he.symm ▸ Submodule.zero_mem _)
  have hPol : zornPolar x y = 0 := by
    have h := zornNorm_add x y
    rw [hSing _ (U.add_mem hx hy), hSing x hx, hSing y hy, zero_add, zero_add] at h
    exact h.symm
  obtain ⟨a,b,c,hxABC⟩ := hSpan x (hUW hx)
  obtain ⟨d,e,f,hyDEF⟩ := hSpan y (hUW hy)
  obtain ⟨s,hs,t,ht⟩ := zorn_null_in_smooth_frame_is_scaled_parameter p q z hp hq hpq hpz hqz hz
    a b c (hxABC ▸ hSing x hx) (hxABC ▸ hx0)
  obtain ⟨r,hr,u,hu⟩ := zorn_null_in_smooth_frame_is_scaled_parameter p q z hp hq hpq hpz hqz hz
    d e f (hyDEF ▸ hSing y hy) (hyDEF ▸ hy0)
  rw [hxABC,ht,hyDEF,hu,zornPolar_smul_left,zornPolar_smul_right] at hPol
  have htu : t = u := by
    by_contra hne
    exact (mul_ne_zero hs (mul_ne_zero hr (hParam t u hne))) hPol
  apply hyNot
  rw [Submodule.mem_span_singleton]
  refine ⟨r * s⁻¹, ?_⟩
  rw [hxABC,ht,hyDEF,hu,htu,smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]

end OctonionRank
