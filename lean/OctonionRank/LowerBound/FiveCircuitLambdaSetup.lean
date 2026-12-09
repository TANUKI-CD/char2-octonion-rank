import OctonionRank.LowerBound.FiveCircuitCompressed

/-! Linear-map packaging of the compressed slice and its adjugate expansion at a radical input,
ready for the polarized Schur inequality. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

/-- `λ` as a linear form. -/
def lamLin (_ : FiveSparse d E u v e₁ e₂ y z) : Vec 8 F →ₗ[F] F :=
  dotLinear (d.b e₁) ∘ₗ LinearMap.applyₗ (d.c e₂) ∘ₗ zornConjLeft

theorem lamLin_apply (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) : sp.lamLin w = sp.lam w :=
  rfl

theorem lam_add (sp : FiveSparse d E u v e₁ e₂ y z) (w w' : Vec 8 F) :
    sp.lam (w + w') = sp.lam w + sp.lam w' := by
  rw [← lamLin_apply, map_add]; rfl

theorem lam_smul (sp : FiveSparse d E u v e₁ e₂ y z) (c : F) (w : Vec 8 F) :
    sp.lam (c • w) = c * sp.lam w := by
  rw [← lamLin_apply, map_smul]; rfl

theorem conj_left_add_smul (x w t : Vec 8 F) (s : F) :
    zorn (zornConjugate (x + s • w)) t = zorn (zornConjugate x) t + s • zorn (zornConjugate w) t := by
  change zornConjLeft (x + s • w) t = zornConjLeft x t + s • zornConjLeft w t
  rw [map_add, map_smul]
  rfl

/-- The linear Taylor coefficient of the adjugate. -/
def adj1 (sp : FiveSparse d E u v e₁ e₂ y z) (x w t : Vec 8 F) : Vec 8 F :=
  sp.lam x • zorn (zornConjugate w) t + sp.lam w • zorn (zornConjugate x) t -
    dot (d.b e₁) (zorn (zornConjugate x) t) • zorn (zornConjugate w) (d.c e₂) -
    dot (d.b e₁) (zorn (zornConjugate w) t) • zorn (zornConjugate x) (d.c e₂)

theorem dot_add_smul_right (q a b : Vec 8 F) (s : F) : dot q (a + s • b) = dot q a + s * dot q b := by
  change dotLinear q (a + s • b) = _
  rw [map_add, map_smul]; rfl

/-- The quadratic expansion of the adjugate along a line. -/
theorem adj_expand (sp : FiveSparse d E u v e₁ e₂ y z) (x w t : Vec 8 F) (s : F) :
    sp.adj (x + s • w) t = sp.adj x t + s • sp.adj1 x w t + s ^ 2 • sp.adj w t := by
  simp only [adj, adj1, sp.lam_add, sp.lam_smul, conj_left_add_smul, dot_add_smul_right]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adj1_mem_U (sp : FiveSparse d E u v e₁ e₂ y z) (x w t : Vec 8 F) : sp.adj1 x w t ∈ sp.U := by
  rw [mem_U]
  change dotLinear (d.b e₁) _ = 0
  simp only [adj1, map_sub, map_add, map_smul, smul_eq_mul]
  change sp.lam x * dot (d.b e₁) _ + sp.lam w * dot (d.b e₁) _ -
    dot (d.b e₁) _ * dot (d.b e₁) _ - dot (d.b e₁) _ * dot (d.b e₁) _ = 0
  simp only [lam]
  ring

/-- The adjugate at `w` as a map `V → U`. -/
noncomputable def adjMap (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) : sp.V →ₗ[F] sp.U where
  toFun t := ⟨sp.adj w t, sp.adj_mem_U w t⟩
  map_add' a b := by
    apply Subtype.ext
    change sp.adj w (a + b : Vec 8 F) = sp.adj w a + sp.adj w b
    simp only [adj]
    rw [show zorn (zornConjugate w) ((a : Vec 8 F) + b) =
      zorn (zornConjugate w) a + zorn (zornConjugate w) b from zorn_add_right _ _ _]
    rw [show dot (d.b e₁) (zorn (zornConjugate w) a + zorn (zornConjugate w) b) =
      dot (d.b e₁) (zorn (zornConjugate w) a) + dot (d.b e₁) (zorn (zornConjugate w) b) by
        change dotLinear (d.b e₁) _ = _; rw [map_add]; rfl]
    rw [smul_add, add_smul]
    abel
  map_smul' c a := by
    apply Subtype.ext
    change sp.adj w (c • (a : Vec 8 F)) = c • sp.adj w a
    simp only [adj]
    rw [show zorn (zornConjugate w) (c • (a : Vec 8 F)) = c • zorn (zornConjugate w) a from
      zorn_smul_right _ _ _]
    rw [show dot (d.b e₁) (c • zorn (zornConjugate w) a) = c * dot (d.b e₁) (zorn (zornConjugate w) a) by
      change dotLinear (d.b e₁) _ = _; rw [map_smul]; rfl]
    rw [smul_sub, smul_comm c (sp.lam w), mul_smul]

theorem adjMap_apply (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) (t : sp.V) :
    ((sp.adjMap w t : sp.U) : Vec 8 F) = sp.adj w t := rfl

theorem adj1_add (sp : FiveSparse d E u v e₁ e₂ y z) (x w w' t : Vec 8 F) :
    sp.adj1 x (w + w') t = sp.adj1 x w t + sp.adj1 x w' t := by
  have h := conj_left_add_smul w w' t 1
  have hp := conj_left_add_smul w w' (d.c e₂) 1
  rw [one_smul, one_smul] at h hp
  simp only [adj1, sp.lam_add, h, hp]
  rw [show dot (d.b e₁) (zorn (zornConjugate w) t + zorn (zornConjugate w') t) =
    dot (d.b e₁) (zorn (zornConjugate w) t) + dot (d.b e₁) (zorn (zornConjugate w') t) by
      change dotLinear (d.b e₁) _ = _; rw [map_add]; rfl]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adj1_smul (sp : FiveSparse d E u v e₁ e₂ y z) (x w t : Vec 8 F) (c : F) :
    sp.adj1 x (c • w) t = c • sp.adj1 x w t := by
  have h : zorn (zornConjugate (c • w)) t = c • zorn (zornConjugate w) t := by
    have := conj_left_add_smul 0 w t c
    rwa [zero_add, show zornConjugate (0 : Vec 8 F) = 0 by
      funext i; fin_cases i <;> simp [zornConjugate], show zorn 0 t = 0 by
      funext i; fin_cases i <;> simp [zorn], zero_add] at this
  have hp : zorn (zornConjugate (c • w)) (d.c e₂) = c • zorn (zornConjugate w) (d.c e₂) := by
    have := conj_left_add_smul 0 w (d.c e₂) c
    rwa [zero_add, show zornConjugate (0 : Vec 8 F) = 0 by
      funext i; fin_cases i <;> simp [zornConjugate], show zorn 0 (d.c e₂) = 0 by
      funext i; fin_cases i <;> simp [zorn], zero_add] at this
  simp only [adj1, sp.lam_smul, h, hp]
  rw [show dot (d.b e₁) (c • zorn (zornConjugate w) t) = c * dot (d.b e₁) (zorn (zornConjugate w) t) by
    change dotLinear (d.b e₁) _ = _; rw [map_smul]; rfl]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adj1_add_arg (sp : FiveSparse d E u v e₁ e₂ y z) (x w t t' : Vec 8 F) :
    sp.adj1 x w (t + t') = sp.adj1 x w t + sp.adj1 x w t' := by
  simp only [adj1, zorn_add_right]
  rw [show ∀ a b : Vec 8 F, dot (d.b e₁) (a + b) = dot (d.b e₁) a + dot (d.b e₁) b from
    fun a b => by change dotLinear (d.b e₁) _ = _; rw [map_add]; rfl]
  rw [show ∀ a b : Vec 8 F, dot (d.b e₁) (a + b) = dot (d.b e₁) a + dot (d.b e₁) b from
    fun a b => by change dotLinear (d.b e₁) _ = _; rw [map_add]; rfl]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adj1_smul_arg (sp : FiveSparse d E u v e₁ e₂ y z) (x w t : Vec 8 F) (c : F) :
    sp.adj1 x w (c • t) = c • sp.adj1 x w t := by
  simp only [adj1, zorn_smul_right]
  rw [show ∀ a : Vec 8 F, dot (d.b e₁) (c • a) = c * dot (d.b e₁) a from
    fun a => by change dotLinear (d.b e₁) _ = _; rw [map_smul]; rfl]
  rw [show ∀ a : Vec 8 F, dot (d.b e₁) (c • a) = c * dot (d.b e₁) a from
    fun a => by change dotLinear (d.b e₁) _ = _; rw [map_smul]; rfl]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The linear coefficient as a linear map of the direction into maps `V → U`. -/
noncomputable def adj1Map (sp : FiveSparse d E u v e₁ e₂ y z) (x : Vec 8 F)
    (W : Submodule F (Vec 8 F)) : W →ₗ[F] (sp.V →ₗ[F] sp.U) where
  toFun w :=
    { toFun := fun t => ⟨sp.adj1 x w t, sp.adj1_mem_U x w t⟩
      map_add' := fun a b => Subtype.ext (sp.adj1_add_arg x w a b)
      map_smul' := fun c a => Subtype.ext (sp.adj1_smul_arg x w a c) }
  map_add' w w' := by
    apply LinearMap.ext; intro t; apply Subtype.ext
    exact sp.adj1_add x w w' t
  map_smul' c w := by
    apply LinearMap.ext; intro t; apply Subtype.ext
    exact sp.adj1_smul x w t c

theorem adj1Map_apply (sp : FiveSparse d E u v e₁ e₂ y z) (x : Vec 8 F)
    (W : Submodule F (Vec 8 F)) (w : W) (t : sp.V) :
    ((sp.adj1Map x W w t : sp.U) : Vec 8 F) = sp.adj1 x w t := rfl

/-- The direction weights of the core labels. -/
def wtsMap (sp : FiveSparse d E u v e₁ e₂ y z) (W : Submodule F (Vec 8 F)) :
    W →ₗ[F] (sp.core → F) :=
  LinearMap.pi fun i => (dotLinear (d.a i.1)).comp W.subtype

theorem wtsMap_apply (sp : FiveSparse d E u v e₁ e₂ y z) (W : Submodule F (Vec 8 F)) (w : W) :
    sp.wtsMap W w = sp.wts w := rfl

theorem wts_add_smul (sp : FiveSparse d E u v e₁ e₂ y z) (x w : Vec 8 F) (s : F) :
    sp.wts (x + s • w) = sp.wts x + s • sp.wts w := by
  funext i
  change dotLinear (d.a i.1) (x + s • w) = _
  rw [map_add, map_smul]; rfl

end FiveSparse

end OctonionRank
