import OctonionRank.LowerBound.HyperbolicFrames
import OctonionRank.LowerBound.EightLabelSlices
import OctonionRank.Statements.ExclusionStatements

/-! Reduction of the regular ten-label flat to the canonical frame in which the
two-dimensional annihilator is spanned by the two split idempotents `e₀,e₇`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Coefficient vector of the covector `x ↦ dot a (e x)`. -/
def regularTenFlatPullback (e : Vec 8 F →ₗ[F] Vec 8 F) (a : Vec 8 F) : Vec 8 F :=
  fun j => dot a (e (Pi.single j 1))

theorem dot_regularTenFlatPullback (e : Vec 8 F →ₗ[F] Vec 8 F) (a x : Vec 8 F) :
    dot (regularTenFlatPullback e a) x = dot a (e x) := by
  have hx : e x = ∑ j, x j • e (Pi.single j 1) := by
    have h : x = ∑ j, x j • (Pi.single j 1 : Vec 8 F) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul]
  rw [hx]
  simp only [dot, regularTenFlatPullback, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The pullback as a linear map on coefficient vectors. -/
def regularTenFlatPullbackLinear (e : Vec 8 F →ₗ[F] Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := regularTenFlatPullback e
  map_add' a b := by
    funext j
    simp [regularTenFlatPullback, dot, add_mul, Finset.sum_add_distrib]
  map_smul' s a := by
    funext j
    simp [regularTenFlatPullback, dot, Finset.mul_sum, mul_assoc]

theorem regularTenFlatPullback_injective (e : Vec 8 F ≃ₗ[F] Vec 8 F) :
    Function.Injective (regularTenFlatPullbackLinear (F := F) e.toLinearMap) := by
  rw [← LinearMap.ker_eq_bot]
  refine le_antisymm (fun a ha => ?_) bot_le
  have h (x : Vec 8 F) : dot a (e x) = 0 := by
    change dot a (e.toLinearMap x) = 0
    rw [← dot_regularTenFlatPullback]
    have ha' : regularTenFlatPullback e.toLinearMap a = 0 := ha
    rw [ha']
    simp [dot]
  have hz : a = 0 := by
    funext i
    have hi := h (e.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply] at hi
    simpa [dot, Pi.single_apply] using hi
  rw [hz]
  exact Submodule.zero_mem _

/-- Transport of a decomposition by an autotopy. -/
def Decomposition.regularTenFlatTransport {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (g : ZornAutotopy F) :
    Decomposition (zornTensor : Tensor 8 8 8 F) r :=
  Decomposition.ofEval (fun t => regularTenFlatPullbackLinear g.first.toLinearMap (d.a t))
    (fun t => regularTenFlatPullbackLinear g.second.toLinearMap (d.b t))
    (fun t => g.output.symm (d.c t)) (by
      intro x y
      rw [eval_zornTensor]
      have h := congrArg g.output.symm (g.law x y)
      rw [LinearEquiv.symm_apply_apply, ← eval_zornTensor, d.eval_eq] at h
      rw [← h]
      funext o
      have hs : (fun o => ∑ t, dot (d.a t) (g.first x) * dot (d.b t) (g.second y) * d.c t o) =
          ∑ t, (dot (d.a t) (g.first x) * dot (d.b t) (g.second y)) • d.c t := by
        funext o
        simp [Finset.sum_apply]
      rw [hs, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [regularTenFlatPullbackLinear, LinearMap.coe_mk, AddHom.coe_mk,
        dot_regularTenFlatPullback]
      rfl)

theorem regularTenFlatTransport_dot_a {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (g : ZornAutotopy F) (t : Fin r)
    (x : Vec 8 F) : dot ((d.regularTenFlatTransport g).a t) x = dot (d.a t) (g.first x) :=
  dot_regularTenFlatPullback _ _ _

theorem regularTenFlatTransport_finrank_a {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (g : ZornAutotopy F)
    (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.regularTenFlatTransport g).a S) =
      finrank F (labelSpan (F := F) d.a S) :=
  finrank_labelSpan_unchanged_of_injective d.a S _ (regularTenFlatPullback_injective g.first)

theorem regularTenFlatTransport_finrank_b {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (g : ZornAutotopy F)
    (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.regularTenFlatTransport g).b S) =
      finrank F (labelSpan (F := F) d.b S) :=
  finrank_labelSpan_unchanged_of_injective d.b S _ (regularTenFlatPullback_injective g.second)

theorem regularTenFlatTransport_finrank_c {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (g : ZornAutotopy F)
    (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.regularTenFlatTransport g).c S) =
      finrank F (labelSpan (F := F) d.c S) :=
  finrank_labelSpan_unchanged_of_injective d.c S g.output.symm.toLinearMap
    g.output.symm.injective

/-- The two split idempotents of the Zorn coordinates. -/
def zornIdempotentFirst : Vec 8 F := Pi.single 0 1

def zornIdempotentLast : Vec 8 F := Pi.single 7 1

/-- A two-dimensional polar-regular input space is the image of the span of the
two split idempotents under the first component of an autotopy. -/
theorem zorn_regular_pencil_idempotent_frame [CharP F 2] [IsAlgClosed F]
    {P : Submodule F (Vec 8 F)} (hReg : ZornPolarRegular P) (hDim : 0 < finrank F P) :
    ∃ g : ZornAutotopy F, g.first zornIdempotentFirst ∈ P ∧ g.first zornIdempotentLast ∈ P := by
  obtain ⟨u, hu, v, hv, huq, hvq, huv⟩ := zorn_exists_hyperbolic_pair hReg hDim
  let V : Submodule F (Vec 8 F) := ⊤
  have hV : ZornPolarRegular V := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  have hreg := pairOrthogonal_regular hV (Submodule.mem_top : u ∈ V)
    (Submodule.mem_top : v ∈ V) huq hvq huv
  have hdim := pairOrthogonal_finrank V (Submodule.mem_top : u ∈ V)
    (Submodule.mem_top : v ∈ V) huq hvq huv
  have hV8 : finrank F V = 8 := by simp [V, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨x, hx, y, hy, hxq, hyq, hxy⟩ := zorn_exists_hyperbolic_pair hreg (by omega)
  obtain ⟨_, hux, hvx⟩ := (mem_pairOrthogonal _ _ _ _).mp hx
  obtain ⟨_, huy, hvy⟩ := (mem_pairOrthogonal _ _ _ _).mp hy
  let q : ZornQuadFrame F := ⟨u, v, x, y, huq, hvq, hxq, hyq, huv, hxy, ⟨hux, hvx⟩, ⟨huy, hvy⟩⟩
  let p : ZornQuadFrame F :=
    ⟨Pi.single 0 1, Pi.single 7 1, Pi.single 1 1, -Pi.single 4 1,
      by simp [zornNorm], by simp [zornNorm], by simp [zornNorm], by simp [zornNorm],
      by simp [zornPolar], by simp [zornPolar],
      ⟨by simp [zornPolar], by simp [zornPolar]⟩, ⟨by simp [zornPolar], by simp [zornPolar]⟩⟩
  obtain ⟨g, h0, h7, _, _⟩ := zorn_autotopy_maps_quad_frame p q
  exact ⟨g, h0 ▸ hu, h7 ▸ hv⟩

/-- Canonical form of a regular ten-label flat: the ten first coefficients vanish on
both split idempotents. -/
def ZornRegularTenFlatCanonical (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (T : Finset (Fin 18)) : Prop :=
  (∀ I : Finset (Fin 18), I.card = 6 →
      finrank F (labelSpan (F := F) d.a I) = 6 ∧
      finrank F (labelSpan (F := F) d.b I) = 6 ∧
      finrank F (labelSpan (F := F) d.c I) = 6) ∧
    T.card = 10 ∧ finrank F (labelSpan (F := F) d.a T) = 6 ∧
    ∀ t ∈ T, d.a t 0 = 0 ∧ d.a t 7 = 0

/-- It suffices to exclude the canonical form. -/
theorem zorn_no_regular_ten_flat_of_canonical [CharP F 2] [IsAlgClosed F]
    (h : ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18)),
      ZornRegularTenFlatCanonical d T → False) :
    ZornNoRegularTenFlat F := by
  intro d hSix T hT hSpan hReg
  have hDim := labelKernel_finrank d.a T
  rw [hSpan] at hDim
  obtain ⟨g, h0, h7⟩ := zorn_regular_pencil_idempotent_frame hReg (by omega)
  let d' := d.regularTenFlatTransport g
  apply h d' T
  refine ⟨fun I hI => ?_, hT, ?_, fun t ht => ?_⟩
  · obtain ⟨ha, hb, hc⟩ := hSix I hI
    exact ⟨(regularTenFlatTransport_finrank_a d g I).trans ha,
      (regularTenFlatTransport_finrank_b d g I).trans hb,
      (regularTenFlatTransport_finrank_c d g I).trans hc⟩
  · exact (regularTenFlatTransport_finrank_a d g T).trans hSpan
  · have e0 := regularTenFlatTransport_dot_a d g t zornIdempotentFirst
    have e7 := regularTenFlatTransport_dot_a d g t zornIdempotentLast
    rw [(mem_labelKernel _ _ _).1 h0 t ht] at e0
    rw [(mem_labelKernel _ _ _).1 h7 t ht] at e7
    simp only [zornIdempotentFirst, zornIdempotentLast, dot, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e0 e7
    exact ⟨e0, e7⟩

end OctonionRank
