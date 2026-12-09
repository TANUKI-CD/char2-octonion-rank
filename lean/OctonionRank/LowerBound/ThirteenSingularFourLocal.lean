import OctonionRank.LowerBound.ThirteenSingularFourRankOne
import OctonionRank.LowerBound.SingularFour
import OctonionRank.LowerBound.SubspaceSupport

/-! The labels active on the standard totally singular four-space. Their first coefficients
restricted to the four-space, their second coefficients on the scalar and exterior blocks of
second inputs, and their exterior output coefficients. Four labels whose scalar coefficients
form a basis are pivots. The nine other active labels form an exact wedge decomposition, and
each pivot row gives a rank-one combination of its first and output factors. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

namespace SingularFourLocal

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)

/-- The first coefficient of label `t` on the standard four-space `(x₀,x₁,x₂,x₃,0,0,0,0)`. -/
def first (t : Fin r) : Dual F (Vec 4 F) :=
  (dotLinear (d.a t)).comp (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVecLin

/-- The second coefficient of label `t` on scalar second inputs `(c,0,0,0,y₀,y₁,y₂,0)`. -/
def scalar (t : Fin r) : Dual F (Vec 4 F) := (dotLinear (d.b t)).comp singularFourScalarInput

/-- The second coefficient of label `t` on exterior second inputs `(0,x₀,x₁,x₂,0,0,0,e)`. -/
def exterior (t : Fin r) : Dual F (Vec 4 F) := (dotLinear (d.b t)).comp singularFourExteriorInput

/-- The exterior output coefficients of label `t`. -/
def output (t : Fin r) (ij : AlternatingPair 4) : F := d.c t (singularFourOutputIndex ij)

/-- The labels active on the standard totally singular four-space. -/
noncomputable def active : Finset (Fin r) :=
  subspaceSupport d.a (LinearMap.range (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVecLin)

theorem first_apply (t : Fin r) (x : Vec 4 F) :
    first d t x = dot (d.a t) ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x) := rfl

theorem first_eq_zero_of_not_mem {t : Fin r} (ht : t ∉ active d) : first d t = 0 := by
  refine LinearMap.ext fun x => ?_
  by_contra hne
  apply ht
  rw [active, mem_subspaceSupport]
  exact ⟨_, ⟨x, rfl⟩, hne⟩

theorem scalar_identity (x pv : Vec 4 F) (o : Fin 8) :
    (Pi.single 0 (dot x pv) : Vec 8 F) o = ∑ t, first d t x * scalar d t pv * d.c t o := by
  have h := d.eval_eq ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x)
    (singularFourScalarInput pv)
  rw [eval_zornTensor, singularFourScalar_pairing] at h
  exact congrFun h o

theorem exterior_identity [CharP F 2] (x y : Vec 4 F) (ij : AlternatingPair 4) :
    elementaryAlternating ij x y = ∑ t, first d t x * exterior d t y * output d t ij := by
  have h := d.eval_eq ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x)
    (singularFourExteriorInput y)
  rw [eval_zornTensor] at h
  have h' := congrFun h (singularFourOutputIndex ij)
  rw [singularFourExterior_pairing] at h'
  exact h'

/-- Scalar coefficients of active labels span the dual of the scalar block. -/
theorem exists_pivots : ∃ J : Fin 4 → Fin r, (∀ k, J k ∈ active d) ∧
    LinearIndependent F (fun k => scalar d (J k)) := by
  let g : active d → Dual F (Vec 4 F) := fun t => scalar d t.1
  have hspan : 4 ≤ finrank F (Submodule.span F (Set.range g)) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨K, hK, hKg⟩ := exists_common_kernel g (d := 1) (by omega)
    obtain ⟨pv, hpvK, hpv0⟩ := exists_mem_ne_zero_of_finrank hK
    apply hpv0
    funext i
    have h := scalar_identity d (Pi.single i 1) pv 0
    rw [Pi.single_eq_same] at h
    have hz : ∑ t, first d t (Pi.single i 1) * scalar d t pv * d.c t 0 = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ active d
      · rw [show scalar d t pv = 0 from hKg pv hpvK ⟨t, ht⟩]
        ring
      · rw [first_eq_zero_of_not_mem d ht]
        simp
    rw [hz] at h
    simpa [dot, Pi.single_apply] using h
  obtain ⟨s, hs⟩ := exists_independent_subfamily g (m := 4) hspan
  exact ⟨fun k => (s k).1, fun k => (s k).2, hs⟩

variable {d}

/-- Split a sum over labels vanishing off the active set into pivots and nonpivots. -/
theorem sum_split {J : Fin 4 → Fin r} (hJ : ∀ k, J k ∈ active d) (hJinj : Function.Injective J)
    (f : Fin r → F) (hf : ∀ t, t ∉ active d → f t = 0) :
    ∑ t, f t = ∑ k, f (J k) + ∑ t ∈ active d \ Finset.univ.image J, f t := by
  classical
  have h1 : ∑ t, f t = ∑ t ∈ active d, f t :=
    (Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => hf t ht)).symm
  have hsub : Finset.univ.image J ⊆ active d := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    exact hJ k
  rw [h1, ← Finset.sum_sdiff hsub, Finset.sum_image (fun a _ b _ h => hJinj h), add_comm]

/-- The pivot rows: the exterior output of each dual scalar input vanishes. -/
theorem row_relation [CharP F 2] {J : Fin 4 → Fin r} (hJ : ∀ k, J k ∈ active d)
    (hJinj : Function.Injective J) (yv : Fin 4 → Vec 4 F)
    (hyv : ∀ k m, scalar d (J k) (yv m) = if k = m then 1 else 0) (k : Fin 4) (x : Vec 4 F)
    (ij : AlternatingPair 4) :
    ∑ t ∈ active d \ Finset.univ.image J, scalar d t (yv k) * first d t x * output d t ij =
      first d (J k) x * (-output d (J k) ij) := by
  classical
  have h := scalar_identity d x (yv k) (singularFourOutputIndex ij)
  rw [Pi.single_eq_of_ne (singularFourOutputIndex_ne_zero ij)] at h
  rw [sum_split hJ hJinj _ (fun t ht => by rw [first_eq_zero_of_not_mem d ht]; simp)] at h
  have hpiv : ∑ m, first d (J m) x * scalar d (J m) (yv k) * d.c (J m) (singularFourOutputIndex ij) =
      first d (J k) x * output d (J k) ij := by
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [hyv m k, ite_eq_right_iff.mpr (fun h => absurd h hm)]; ring) (by simp)]
    rw [hyv k k]
    simp [output]
  rw [hpiv] at h
  have : ∑ t ∈ active d \ Finset.univ.image J, scalar d t (yv k) * first d t x * output d t ij =
      ∑ t ∈ active d \ Finset.univ.image J,
        first d t x * scalar d t (yv k) * d.c t (singularFourOutputIndex ij) := by
    apply Finset.sum_congr rfl
    intro t _
    simp only [output]
    ring
  rw [this]
  linear_combination -h

/-- The nine nonpivot labels form an exact decomposition of the exterior product. -/
noncomputable def nonpivotWedge [CharP F 2] {J : Fin 4 → Fin r} (hJ : ∀ k, J k ∈ active d)
    (hJinj : Function.Injective J) (yv : Fin 4 → Vec 4 F)
    (hyv : ∀ k m, scalar d (J k) (yv m) = if k = m then 1 else 0) :
    WedgeDecomposition F ↥(active d \ Finset.univ.image J) where
  a t := first d t.1
  b t := exterior d t.1 - ∑ k, scalar d t.1 (yv k) • exterior d (J k)
  z t := output d t.1
  slice ij := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, bilinearProduct_apply, smul_eq_mul,
      LinearMap.sub_apply]
    rw [exterior_identity d x y ij, sum_split hJ hJinj _
      (fun t ht => by rw [first_eq_zero_of_not_mem d ht]; simp)]
    rw [← Finset.sum_subtype (active d \ Finset.univ.image J) (fun _ => Iff.rfl) (fun t =>
      output d t ij * (first d t x * (exterior d t y - ∑ k, scalar d t (yv k) * exterior d (J k) y)))]
    have hrows : ∑ t ∈ active d \ Finset.univ.image J,
        output d t ij * (first d t x * ∑ k, scalar d t (yv k) * exterior d (J k) y) =
          ∑ k, exterior d (J k) y * (first d (J k) x * (-output d (J k) ij)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← row_relation hJ hJinj yv hyv k x ij, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, hrows]
    simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      ring
    · apply Finset.sum_congr rfl
      intro t _
      ring

theorem nonpivot_card {J : Fin 4 → Fin r} (hJ : ∀ k, J k ∈ active d)
    (hJinj : Function.Injective J) (h13 : (active d).card = 13) :
    Fintype.card ↥(active d \ Finset.univ.image J) = 9 := by
  classical
  have hsub : Finset.univ.image J ⊆ active d := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    exact hJ k
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset hsub, h13,
    Finset.card_image_of_injective _ hJinj, Finset.card_univ, Fintype.card_fin]

end SingularFourLocal

end OctonionRank
