import OctonionRank.LowerBound.FiveCircuitExpansion

/-! The eleven-term compression.

With the exceptional labels `e₁, e₂` and their sparse inputs `y, z` from `cor_five_singular`, put
`q = d.b e₁`, `p = d.c e₂`, `U = ker q`, `V = ker z`. On `W` the compressed slice
`A_w = P ∘ L_w|_U`, with `P v = v - z(v) p`, is computed by the eleven core labels `S`, and
`Adj(w) = λ(w) L̄_w - (L̄_w p)(q L̄_w)` with `λ(w) = q(L̄_w p)` satisfies
`A_w Adj(w) = N(w) λ(w)` and `Adj(w) A_w = N(w) λ(w)`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- The data of `cor_five_singular` with totally singular radical. -/
structure FiveSparse (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (u v : Vec 8 F) (e₁ e₂ : Fin 18) (y z : Vec 8 F) : Prop where
  fr : FiveFrame d E u v
  sing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0
  h1E : e₁ ∉ E
  h2E : e₂ ∉ E
  ne : e₁ ≠ e₂
  only : ∀ t ∉ E, (∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0) →
    t = e₁ ∨ t = e₂
  halves : (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e₁) w = 0) ∧
      (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a e₂) w = 0) ∨
    (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a e₁) w = 0) ∧
      (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e₂) w = 0)
  hy : ∀ t ∉ E, t ≠ e₁ → dot (d.b t) y = 0
  hy1 : dot (d.b e₁) y = 1
  hz : ∀ t ∉ E, t ≠ e₂ → dot (d.c t) z = 0
  hz2 : dot (d.c e₂) z = 1
  contr : ∀ x, dot (zorn x y) z = 0

theorem five_sparse_exists [CharP F 2] [IsAlgClosed F] [DecidableEq F]
    (h12 : ZornSingularThreeUsesTwelve F)
    {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)} {u v : Vec 8 F}
    (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0) :
    ∃ e₁ e₂ y z, FiveSparse d E u v e₁ e₂ y z := by
  obtain ⟨e₁, e₂, y, z, h1, h2, hne, hOnly, hHalves, hy, hy1, hz, hz2, hc⟩ :=
    fr.cor_five_singular h12 hSing
  exact ⟨e₁, e₂, y, z, fr, hSing, h1, h2, hne, hOnly, hHalves, hy, hy1, hz, hz2, hc⟩

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

/-- The eleven core labels. -/
def core (_ : FiveSparse d E u v e₁ e₂ y z) : Finset (Fin 18) :=
  ((Finset.univ \ E).erase e₁).erase e₂

theorem mem_core (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18) :
    t ∈ sp.core ↔ t ∉ E ∧ t ≠ e₁ ∧ t ≠ e₂ := by
  simp only [core, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- The input hyperplane `U = ker q`. -/
def U (_ : FiveSparse d E u v e₁ e₂ y z) : Submodule F (Vec 8 F) := LinearMap.ker (dotLinear (d.b e₁))

/-- The output hyperplane `V = ker z`. -/
def V (_ : FiveSparse d E u v e₁ e₂ y z) : Submodule F (Vec 8 F) := LinearMap.ker (dotLinear z)

theorem mem_U (sp : FiveSparse d E u v e₁ e₂ y z) (x : Vec 8 F) :
    x ∈ sp.U ↔ dot (d.b e₁) x = 0 := Iff.rfl

theorem mem_V (sp : FiveSparse d E u v e₁ e₂ y z) (x : Vec 8 F) :
    x ∈ sp.V ↔ dot x z = 0 := by
  change dot z x = 0 ↔ _
  rw [fiveCircuit_dot_comm]

/-- `λ(w) = q(L̄_w p)`. -/
def lam (_ : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) : F :=
  dot (d.b e₁) (zorn (zornConjugate w) (d.c e₂))

/-- The projection `P v = v - z(v) p`. -/
def proj (_ : FiveSparse d E u v e₁ e₂ y z) (x : Vec 8 F) : Vec 8 F :=
  x - dot x z • d.c e₂

/-- The adjugate vector `Adj(w) v`. -/
def adj (sp : FiveSparse d E u v e₁ e₂ y z) (w x : Vec 8 F) : Vec 8 F :=
  sp.lam w • zorn (zornConjugate w) x -
    dot (d.b e₁) (zorn (zornConjugate w) x) • zorn (zornConjugate w) (d.c e₂)

theorem adj_mem_U (sp : FiveSparse d E u v e₁ e₂ y z) (w x : Vec 8 F) : sp.adj w x ∈ sp.U := by
  rw [mem_U]
  change dotLinear (d.b e₁) _ = 0
  simp only [adj, map_sub, map_smul, smul_eq_mul]
  change sp.lam w * dot (d.b e₁) _ - dot (d.b e₁) _ * dot (d.b e₁) _ = 0
  simp only [lam]
  ring

theorem c_mem_V (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18) (ht : t ∈ sp.core) :
    d.c t ∈ sp.V := by
  rw [mem_V]
  obtain ⟨htE, _, ht2⟩ := (sp.mem_core t).mp ht
  exact sp.hz t htE ht2

theorem p_dot (sp : FiveSparse d E u v e₁ e₂ y z) : dot (d.c e₂) z = 1 := sp.hz2

/-- The weights of the core labels. -/
def wts (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) : sp.core → F :=
  fun i => dot (d.a i.1) w

/-- The core input map on `U`. -/
def inMap (sp : FiveSparse d E u v e₁ e₂ y z) : sp.U →ₗ[F] (sp.core → F) :=
  LinearMap.pi fun i => (dotLinear (d.b i.1)).comp sp.U.subtype

/-- The core output columns as a map into `V`. -/
noncomputable def outMap (sp : FiveSparse d E u v e₁ e₂ y z) : (sp.core → F) →ₗ[F] sp.V :=
  LinearMap.codRestrict sp.V ((Pi.basisFun F sp.core).constr F fun i => d.c i.1) (by
    intro t
    have h : (Pi.basisFun F sp.core).constr F (fun i => d.c i.1) t = ∑ i, t i • d.c i.1 := by
      simp
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sp.c_mem_V i.1 i.2))

theorem outMap_apply (sp : FiveSparse d E u v e₁ e₂ y z) (t : sp.core → F) :
    (sp.outMap t : Vec 8 F) = ∑ i, t i • d.c i.1 := by
  simp [outMap]

theorem core_sub (sp : FiveSparse d E u v e₁ e₂ y z) : sp.core ⊆ Finset.univ \ E := by
  intro t ht
  simpa using ((sp.mem_core t).mp ht).1

/-- **The compressed slice.** For `w ∈ W` and `x ∈ U`, the core labels compute `P (w x)`. -/
theorem slice_eq (sp : FiveSparse d E u v e₁ e₂ y z) {w : Vec 8 F} (hw : w ∈ labelKernel d.a E)
    (x : sp.U) :
    (sp.outMap (termDiagonal (sp.wts w) (sp.inMap x)) : Vec 8 F) = sp.proj (zorn w x) := by
  classical
  have hsum := zorn_local_term_sum d (Finset.univ \ E) w x (fun i hi => (mem_labelKernel _ _ _).mp hw i (by simpa using hi))
  have hx1 : dot (d.b e₁) (x : Vec 8 F) = 0 := x.2
  have h1L : e₁ ∈ Finset.univ \ E := by simpa using sp.h1E
  have h2L : e₂ ∈ (Finset.univ \ E).erase e₁ := Finset.mem_erase.mpr ⟨sp.ne.symm, by simpa using sp.h2E⟩
  rw [← Finset.add_sum_erase _ _ h1L, ← Finset.add_sum_erase _ _ h2L, hx1, mul_zero, zero_smul,
    zero_add] at hsum
  change zorn w x = (dot (d.a e₂) w * dot (d.b e₂) x) • d.c e₂ +
    ∑ t ∈ sp.core, (dot (d.a t) w * dot (d.b t) x) • d.c t at hsum
  have hL : ∑ i : sp.core, (termDiagonal (sp.wts w) (sp.inMap x)) i • d.c i.1 =
      ∑ t ∈ sp.core, (dot (d.a t) w * dot (d.b t) x) • d.c t :=
    Finset.sum_coe_sort sp.core (fun t => (dot (d.a t) w * dot (d.b t) x) • d.c t)
  have hdot : dot (zorn w x) z = dot (d.a e₂) w * dot (d.b e₂) x := by
    rw [hsum, fiveCircuit_dot_comm]
    change dotLinear z _ = _
    rw [map_add, map_smul, map_sum]
    have h0 : ∀ t ∈ sp.core, dotLinear z ((dot (d.a t) w * dot (d.b t) x) • d.c t) = 0 := by
      intro t ht
      rw [map_smul]
      change _ • dot z (d.c t) = 0
      rw [fiveCircuit_dot_comm z (d.c t), (sp.mem_V _).mp (sp.c_mem_V t ht), smul_zero]
    rw [Finset.sum_eq_zero h0, add_zero]
    change _ • dot z (d.c e₂) = _
    rw [fiveCircuit_dot_comm z (d.c e₂), sp.hz2, smul_eq_mul, mul_one]
  rw [sp.outMap_apply, hL, proj, hdot]
  conv_rhs => rw [hsum]
  abel

theorem dot_sub_smul_left (z a b : Vec 8 F) (c₁ c₂ : F) :
    dot (c₁ • a - c₂ • b) z = c₁ * dot a z - c₂ * dot b z := by
  rw [fiveCircuit_dot_comm]
  change dotLinear z _ = _
  rw [map_sub, map_smul, map_smul]
  change c₁ * dot z a - c₂ * dot z b = _
  rw [fiveCircuit_dot_comm z a, fiveCircuit_dot_comm z b]

/-- `A_w Adj(w) = N(w) λ(w)` on `V`. -/
theorem slice_adj (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) (x : Vec 8 F)
    (hx : x ∈ sp.V) :
    sp.proj (zorn w (sp.adj w x)) = (zornNorm w * sp.lam w) • x := by
  have hx' : dot x z = 0 := (sp.mem_V x).mp hx
  have hz1 : dot (d.c e₂) z = 1 := sp.hz2
  set c := dot (d.b e₁) (zorn (zornConjugate w) x)
  have hX : zorn w (sp.adj w x) =
      (sp.lam w * zornNorm w) • x - (c * zornNorm w) • d.c e₂ := by
    change zornLeft w (sp.adj w x) = _
    simp only [adj, map_sub, map_smul]
    change sp.lam w • zorn w (zorn (zornConjugate w) x) -
      c • zorn w (zorn (zornConjugate w) (d.c e₂)) = _
    rw [zorn_left_conjugate, zorn_left_conjugate, smul_smul, smul_smul]
  rw [proj, hX, dot_sub_smul_left, hx', hz1]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `Adj(w) A_w = N(w) λ(w)` on `U`. -/
theorem adj_slice (sp : FiveSparse d E u v e₁ e₂ y z) (w : Vec 8 F) (x : Vec 8 F)
    (hx : x ∈ sp.U) :
    sp.adj w (sp.proj (zorn w x)) = (zornNorm w * sp.lam w) • x := by
  have hx' : dot (d.b e₁) x = 0 := hx
  set k := dot (zorn w x) z
  have hL : zorn (zornConjugate w) (sp.proj (zorn w x)) =
      zornNorm w • x - k • zorn (zornConjugate w) (d.c e₂) := by
    change zornLeft (zornConjugate w) (zorn w x - k • d.c e₂) = _
    rw [map_sub, map_smul]
    change zorn (zornConjugate w) (zorn w x) - _ = _
    rw [zorn_conjugate_left]
    rfl
  have hq : dot (d.b e₁) (zornNorm w • x - k • zorn (zornConjugate w) (d.c e₂)) =
      zornNorm w * 0 - k * sp.lam w := by
    change dotLinear (d.b e₁) _ = _
    rw [map_sub, map_smul, map_smul]
    change zornNorm w * dot (d.b e₁) x - k * dot (d.b e₁) _ = _
    rw [hx']
    rfl
  rw [adj, hL, hq]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end FiveSparse

end OctonionRank
