import OctonionRank.LowerBound.SpinKoszul
import OctonionRank.LowerBound.ExactRankSum
import OctonionRank.Reductions.Restriction

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2]

def termKoszulAlternating (a : Vec 3 F) : Vec 3 F →ₗ[F] Vec 3 F where
  toFun x := ![a 2 * x 1 + a 1 * x 2, a 2 * x 0 + a 0 * x 2, a 1 * x 0 + a 0 * x 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' s x := by funext i; fin_cases i <;> simp <;> ring

omit [CharP F 2] in
theorem term_koszul_alternating_symm (a x y : Vec 3 F) :
    dot (termKoszulAlternating a x) y = dot x (termKoszulAlternating a y) := by
  simp [termKoszulAlternating,dot,Fin.sum_univ_succ]
  ring

theorem term_koszul_alternating_range (a : Vec 3 F) (ha : a ≠ 0) :
    (termKoszulAlternating a).range = (dotLinear a).ker := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change dot a (termKoszulAlternating a x) = 0
    simp [dot,termKoszulAlternating,Fin.sum_univ_succ]
    linear_combination (a 0 * a 2 * x 1 + a 0 * a 1 * x 2 + a 1 * a 2 * x 0) * hTwo
  · intro x hx
    change dot a x = 0 at hx
    simp [dot,Fin.sum_univ_succ] at hx
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    fin_cases i
    · change a 0 ≠ 0 at hi
      refine ⟨![0,x 2 / a 0,x 1 / a 0],?_⟩
      funext j
      fin_cases j <;> simp [termKoszulAlternating] <;>
        field_simp [hi]; linear_combination hx - a 0 * x 0 * hTwo
    · change a 1 ≠ 0 at hi
      refine ⟨![x 2 / a 1,0,x 0 / a 1],?_⟩
      funext j
      fin_cases j <;> simp [termKoszulAlternating] <;>
        field_simp [hi]; linear_combination hx - a 1 * x 1 * hTwo
    · change a 2 ≠ 0 at hi
      refine ⟨![x 1 / a 2,x 0 / a 2,0],?_⟩
      funext j
      fin_cases j <;> simp [termKoszulAlternating] <;>
        field_simp [hi]; linear_combination hx - a 2 * x 2 * hTwo

theorem term_koszul_alternating_rank_le_two (a : Vec 3 F) :
    finrank F (termKoszulAlternating a).range ≤ 2 := by
  by_cases ha : a = 0
  · subst a
    have h : termKoszulAlternating (0 : Vec 3 F) = 0 := by
      apply LinearMap.ext
      intro x
      funext i
      fin_cases i <;> simp [termKoszulAlternating]
    rw [h,LinearMap.range_zero,finrank_bot]
    decide
  · have h : dotLinear a ≠ 0 := by
      intro hz
      exact ha (funext fun i => by
        have h := LinearMap.congr_fun hz (Pi.single i 1)
        change dot a (Pi.single i 1) = 0 at h
        simpa [dot,Pi.single_apply,mul_ite] using h)
    have hr := Module.Dual.finrank_ker_add_one_of_ne_zero h
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
    rw [term_koszul_alternating_range a ha]
    omega

def termKoszulEval (b : Dual F (Vec 4 F × Vec 4 F)) :
    SpinKoszulCoordinates F →ₗ[F] Vec 3 F where
  toFun
    | ⟨u₀,v₀,u₁,v₁,u₂,v₂⟩ => ![b (u₀,v₀),b (u₁,v₁),b (u₂,v₂)]
  map_add' := by
    rintro ⟨u₀,v₀,u₁,v₁,u₂,v₂⟩ ⟨x₀,y₀,x₁,y₁,x₂,y₂⟩
    funext i
    fin_cases i <;> simp [← Prod.mk_add_mk]
  map_smul' := by
    rintro s ⟨u₀,v₀,u₁,v₁,u₂,v₂⟩
    funext i
    fin_cases i <;> simp [← Prod.smul_mk]

def termKoszulColumns (c : Vec 4 F × Vec 4 F) :
    Vec 3 F →ₗ[F] SpinKoszulCoordinates F where
  toFun x := (x 0 • c.1,x 0 • c.2,x 1 • c.1,x 1 • c.2,x 2 • c.1,x 2 • c.2)
  map_add' x y := by simp [add_smul,Prod.mk_add_mk]
  map_smul' t x := by simp [mul_smul,Prod.smul_mk]

def termKoszul (a : Vec 3 F) (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) :
    SpinKoszulCoordinates F →ₗ[F] SpinKoszulCoordinates F :=
  (termKoszulColumns c).comp ((termKoszulAlternating a).comp (termKoszulEval b))

theorem term_koszul_rank_le_two (a : Vec 3 F) (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) :
    finrank F (termKoszul a b c).range ≤ 2 := by
  unfold termKoszul
  rw [LinearMap.range_comp]
  have h : ((termKoszulAlternating a).comp (termKoszulEval b)).range ≤
      (termKoszulAlternating a).range := LinearMap.range_comp_le_range _ _
  exact (Submodule.finrank_map_le _ _).trans ((Submodule.finrank_mono h).trans
    (term_koszul_alternating_rank_le_two a))

omit [CharP F 2] in
theorem term_koszul_columns_injective {c : Vec 4 F × Vec 4 F} (hc : c ≠ 0) :
    Function.Injective (termKoszulColumns c) := by
  apply LinearMap.ker_eq_bot.mp
  ext w
  rw [LinearMap.mem_ker,Submodule.mem_bot]
  refine ⟨fun hw => ?_,fun h => h.symm ▸ map_zero _⟩
  have h (i : Fin 3) (he : (w i) • c = 0) : w i = 0 := (smul_eq_zero.mp he).resolve_right hc
  have h₀ : w 0 • c = 0 := by
    apply Prod.ext
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.1) hw
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.2.1) hw
  have h₁ : w 1 • c = 0 := by
    apply Prod.ext
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.2.2.1) hw
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.2.2.2.1) hw
  have h₂ : w 2 • c = 0 := by
    apply Prod.ext
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.2.2.2.2.1) hw
    · exact congrArg (fun x : SpinKoszulCoordinates F => x.2.2.2.2.2) hw
  funext i
  fin_cases i
  · exact h 0 h₀
  · exact h 1 h₁
  · exact h 2 h₂

omit [CharP F 2] in
theorem term_koszul_eval_surjective {b : Dual F (Vec 4 F × Vec 4 F)} (hb : b ≠ 0) :
    Function.Surjective (termKoszulEval b) := by
  have h : ∃ x, b x ≠ 0 := by
    by_contra! h
    exact hb (LinearMap.ext h)
  obtain ⟨w,hw⟩ := h
  let v := (b w)⁻¹ • w
  have hv : b v = 1 := by
    change b ((b w)⁻¹ • w) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  intro x
  refine ⟨(x 0 • v.1,x 0 • v.2,x 1 • v.1,x 1 • v.2,x 2 • v.1,x 2 • v.2),?_⟩
  funext i
  fin_cases i
  · change b (x 0 • v) = x 0
    rw [map_smul,hv,smul_eq_mul,mul_one]
  · change b (x 1 • v) = x 1
    rw [map_smul,hv,smul_eq_mul,mul_one]
  · change b (x 2 • v) = x 2
    rw [map_smul,hv,smul_eq_mul,mul_one]

theorem spin_koszul_cross_pairing_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 12) (a : ι → Vec 3 F)
    (b : ι → Dual F (Vec 4 F × Vec 4 F)) (c : ι → Vec 4 F × Vec 4 F)
    (hK : ∀ x, spinKoszulEquiv x = ∑ i, termKoszul (a i) (b i) (c i) x)
    (i j : ι) (hij : i ≠ j) (haI : a i ≠ 0) (haJ : a j ≠ 0) (hbJ : b j ≠ 0) (hcI : c i ≠ 0)
    (r₀ r₁ s₀ s₁ : F)
    (hr : dot (a i) ![r₀ ^ 2,r₀*r₁,r₁ ^ 2] = 0)
    (hs : dot (a j) ![s₀ ^ 2,s₀*s₁,s₁ ^ 2] = 0) :
    (r₀*s₁ + r₁*s₀) *
      (s₀ * (r₀ * b i ((c j).1,0) + r₁ * b i ((c j).2,0)) +
       s₁ * (r₀ * b i (0,(c j).1) + r₁ * b i (0,(c j).2))) = 0 := by
  classical
  let A (k : ι) := termKoszul (a k) (b k) (c k)
  let y := spinKoszulVeronese s₀ s₁ (c j).1 (c j).2
  have hDim : finrank F (SpinKoszulCoordinates F) = 24 := by
    simp [SpinKoszulCoordinates,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  have hRank : ∑ k, finrank F (A k).range ≤ finrank F (SpinKoszulCoordinates F) := by
    calc
      ∑ k, finrank F (A k).range ≤ ∑ _ : ι, 2 := Finset.sum_le_sum
        (fun k _ => term_koszul_rank_le_two (a k) (b k) (c k))
      _ = _ := by simp [hι,hDim]
  have hS : ![s₀ ^ 2,s₀*s₁,s₁ ^ 2] ∈ (termKoszulAlternating (a j)).range := by
    rwa [term_koszul_alternating_range _ haJ,LinearMap.mem_ker]
  obtain ⟨v,hv⟩ := hS
  obtain ⟨w,hw⟩ := term_koszul_eval_surjective hbJ v
  have hy : y ∈ (A j).range := by
    refine ⟨w,?_⟩
    change termKoszulColumns (c j) (termKoszulAlternating (a j) (termKoszulEval (b j) w)) = y
    rw [hw,hv]
    rfl
  have h := inverse_kills_cross_labels_of_exact_rank_sum spinKoszulEquiv A hK hRank i j hij y hy
  have h0 : termKoszulAlternating (a i) (termKoszulEval (b i) (spinKoszulEquiv.symm y)) = 0 := by
    apply term_koszul_columns_injective hcI
    rw [map_zero]
    exact h
  have hR : ![r₀ ^ 2,r₀*r₁,r₁ ^ 2] ∈ (termKoszulAlternating (a i)).range := by
    rwa [term_koszul_alternating_range _ haI,LinearMap.mem_ker]
  obtain ⟨v,hv⟩ := hR
  have hpair : dot ![r₀ ^ 2,r₀*r₁,r₁ ^ 2] (termKoszulEval (b i) (spinKoszulEquiv.symm y)) = 0 := by
    rw [← hv,term_koszul_alternating_symm,h0]
    simp [dot]
  let b₀ := (b i).comp (LinearMap.inl F (Vec 4 F) (Vec 4 F))
  let b₁ := (b i).comp (LinearMap.inr F (Vec 4 F) (Vec 4 F))
  have hL (w : SpinKoszulCoordinates F) :
      spinKoszulPair r₀ r₁ b₀ b₁ w = dot ![r₀ ^ 2,r₀*r₁,r₁ ^ 2] (termKoszulEval (b i) w) := by
    rcases w with ⟨u₀,v₀,u₁,v₁,u₂,v₂⟩
    have hB (u v : Vec 4 F) : b₀ u + b₁ v = b i (u,v) := by
      change b i (u,0) + b i (0,v) = _
      rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    simp [spinKoszulPair,dot,termKoszulEval,Fin.sum_univ_succ,hB]
    ring
  have h' := spin_koszul_inverse_pairing r₀ r₁ s₀ s₁ b₀ b₁ (c j).1 (c j).2
  rw [hL] at h'
  exact h'.symm.trans hpair

end OctonionRank
