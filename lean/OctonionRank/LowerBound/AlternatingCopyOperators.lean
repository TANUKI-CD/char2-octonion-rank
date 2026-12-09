import OctonionRank.LowerBound.StandardSpinSlices
import OctonionRank.LowerBound.SmoothConicFrame

namespace OctonionRank

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem alternating_operator_scalar_on_regular_plane
    (B : V →ₗ[F] V →ₗ[F] F)
    (hAlt : ∀ v, B v v = 0) (hSym : ∀ v w, B v w = B w v)
    (A : V →ₗ[F] V) (W : Submodule F V) (hW : finrank F W = 2)
    (hPres : ∀ w ∈ W, A w ∈ W)
    (hOp : ∀ v, B v (A v) = 0)
    (p q : V) (hp : p ∈ W) (hq : q ∈ W) (hpq : B p q = 1) :
    ∃ s : F, ∀ v ∈ W, A v = s • v := by
  have hqp : B q p = 1 := (hSym q p).trans hpq
  have hp0 : p ≠ 0 := by
    intro h
    rw [h,map_zero] at hpq
    exact zero_ne_one hpq
  have hq0 : q ≠ 0 := by
    intro h
    rw [h,map_zero] at hpq
    exact zero_ne_one hpq
  have hLine : q ∉ Submodule.span F {p} := by
    intro hl
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hl
    rw [map_smul,hAlt,smul_zero] at hpq
    exact zero_ne_one hpq
  let S := Submodule.span F {p}
  have hSpan : S ⊔ Submodule.span F {q} = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq))
    · change finrank F W ≤ finrank F ↥((Submodule.span F {p}) ⊔ Submodule.span F {q})
      rw [Submodule.finrank_sup_span_singleton hLine,finrank_span_singleton hp0,hW]
  have hRep (v : V) (hv : v ∈ W) : ∃ a b : F, v = a • p + b • q := by
    rw [← hSpan,Submodule.mem_sup] at hv
    obtain ⟨x,hx,y,hy,he⟩ := hv
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a,b,(congrArg₂ (· + ·) ha hb).trans he |>.symm⟩
  obtain ⟨a,b,ha⟩ := hRep (A p) (hPres p hp)
  obtain ⟨c,d,hd⟩ := hRep (A q) (hPres q hq)
  have hb : b = 0 := by
    have h := hOp p
    rw [ha,map_add,map_smul,map_smul,hAlt,hpq,smul_zero,smul_eq_mul,mul_one,zero_add] at h
    exact h
  have hc : c = 0 := by
    have h := hOp q
    rw [hd,map_add,map_smul,map_smul,hqp,hAlt,smul_zero,smul_eq_mul,mul_one,add_zero] at h
    exact h
  rw [hb,zero_smul,add_zero] at ha
  rw [hc,zero_smul,zero_add] at hd
  have hEq : d = a := by
    have h := hOp (p+q)
    rw [map_add A,ha,hd,map_add B,LinearMap.add_apply,map_add,map_add,map_smul,map_smul,
      map_smul,map_smul,hAlt,hAlt,hpq,hqp,smul_zero,smul_zero,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      zero_add,add_zero] at h
    have h' := hAlt (p+q)
    rw [map_add B,LinearMap.add_apply,map_add,map_add,hAlt,hAlt,hpq,hqp,zero_add,add_zero] at h'
    linear_combination h - a * h'
  refine ⟨a,fun v hv => ?_⟩
  obtain ⟨s,t,rfl⟩ := hRep v hv
  rw [map_add,map_smul,map_smul,ha,hd,hEq,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_comm s a,mul_comm t a]

omit [Module.Finite F V] in
theorem alternating_copy_operator_self_adjoint [CharP F 2]
    (B : V →ₗ[F] V →ₗ[F] F) (hSym : ∀ v w, B v w = B w v)
    (A : V →ₗ[F] V) (hAlt : ∀ v, B v (A v) = 0) (v w : V) :
    B v (A w) = B (A v) w := by
  have h := hAlt (v+w)
  rw [map_add A,map_add B,LinearMap.add_apply,map_add,map_add,hAlt v,hAlt w,zero_add,add_zero] at h
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hEq : B v (A w) - B w (A v) = 0 := by
    linear_combination h - B w (A v) * hTwo
  exact (sub_eq_zero.mp hEq).trans (hSym w (A v))

theorem primitive_copy_operator_scalar_of_regular_complement [CharP F 2]
    (B : V →ₗ[F] V →ₗ[F] F)
    (hAlt : ∀ v, B v v = 0) (hSym : ∀ v w, B v w = B w v)
    (hNondeg : ∀ v, (∀ w, B w v = 0) → v = 0)
    (A : V →ₗ[F] V) (hOp : ∀ v, B v (A v) = 0)
    (n : F) (hSquare : ∀ v, A (A v) = n • v)
    (U W : Submodule F V) (hUW : IsCompl U W) (hU : finrank F U = 2) (hW : finrank F W = 2)
    (hAU : ∀ u ∈ U, A u ∈ U) (hAW : ∀ w ∈ W, A w ∈ W)
    (p q : V) (hp : p ∈ U) (hq : q ∈ U) (hpq : B p q = 1) :
    ∃ s : F, A = s • LinearMap.id := by
  obtain ⟨s,hs⟩ := alternating_operator_scalar_on_regular_plane B hAlt hSym A U hU hAU hOp p q hp hq hpq
  have hp0 : p ≠ 0 := by
    intro he
    rw [he,map_zero] at hpq
    exact zero_ne_one hpq
  have hSquareEq (w : V) (hw0 : w ≠ 0) (t : F) (ht : A w = t • w) : t^2 = n := by
    have he := hSquare w
    rw [ht,map_smul,ht,smul_smul,← pow_two] at he
    have h := sub_smul (t^2) n w
    rw [he,sub_self] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hw0)
  have hBoth (w : V) (hw : w ∈ W) : A w = s • w := by
    by_cases hWreg : ∃ v ∈ W, ∃ w ∈ W, B v w ≠ 0
    · obtain ⟨v,hv,b,hb,hvb⟩ := hWreg
      have hvb' : B v ((B v b)⁻¹ • b) = 1 := by
        rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hvb]
      obtain ⟨t,ht⟩ := alternating_operator_scalar_on_regular_plane B hAlt hSym A W hW hAW hOp
        v ((B v b)⁻¹ • b) hv (W.smul_mem _ hb) hvb'
      have hv0 : v ≠ 0 := by
        intro he
        rw [he,map_zero] at hvb
        exact hvb rfl
      have h1 := hSquareEq p hp0 s (hs p hp)
      have h2 := hSquareEq v hv0 t (ht v hv)
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have h : (t-s)^2 = 0 := by
        linear_combination h2 + h1 + (n - t*s) * hTwo
      rw [pow_two,mul_self_eq_zero] at h
      have he : t = s := sub_eq_zero.mp h
      exact he ▸ ht w hw
    · push Not at hWreg
      apply sub_eq_zero.mp
      apply hNondeg
      intro v
      have hv : v ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
      have ha' := alternating_copy_operator_self_adjoint B hSym A hOp a w
      rw [hs a ha,map_smul,LinearMap.smul_apply] at ha'
      rw [map_add B,LinearMap.add_apply,map_sub,map_sub,map_smul,map_smul,
        ha',hWreg b hb (A w) (hAW w hw),hWreg b hb w hw,smul_zero,sub_self,sub_self,add_zero]
  refine ⟨s,LinearMap.ext fun v => ?_⟩
  have hv : v ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  change A (a+b) = s • (a+b)
  rw [map_add,hs a ha,hBoth b hb,smul_add]

end OctonionRank
