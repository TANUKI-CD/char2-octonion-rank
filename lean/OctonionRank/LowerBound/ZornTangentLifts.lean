import OctonionRank.Algebra
import OctonionRank.LowerBound.TangentCommutingLifts
import OctonionRank.Reductions.Restriction

namespace OctonionRank

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The rank-four kernel at a null input is recovered by commuting the two
diagonal lifts of a polar pair of tangent directions. -/
theorem zorn_tangent_lift_recover [CharP R 2]
    (B : Vec 8 R →ₗ[R] L) (C : L →ₗ[R] Vec 8 R) (X Y : L →ₗ[R] L)
    (G : Submodule R (Vec 8 R)) {p y z : Vec 8 R}
    (hRange : (zornLeft (zornConjugate p)).ker ≤ (zornLeft p).range)
    (hpy : zornPolar p y = 0) (hpz : zornPolar p z = 0) (hyz : zornPolar y z = 1)
    (hComm : Function.Commute X Y) (hP : ∀ u, C (B u) = zorn p u)
    (hY : ∀ u, zorn y u - C (X (B u)) ∈ G)
    (hZ : ∀ u, zorn z u - C (Y (B u)) ∈ G)
    {v : Vec 8 R} (hv : zorn p v = 0)
    (hXv : C (X (B v)) = zorn y v) (hYv : C (Y (B v)) = zorn z v) :
    v ∈ (((LinearMap.ker C).map (C.comp X) ⊔
      (LinearMap.ker C).map (C.comp Y)) ⊔ G).map (zornLeft (zornConjugate p)) := by
  have htan (t : Vec 8 R) (ht : zornPolar p t = 0) :
      zorn t v ∈ (zornLeft p).range := by
    apply hRange
    have hp := zorn_polarized_composition p t v
    rw [ht, zero_smul, hv, zorn_zero_right, add_zero] at hp
    exact hp
  obtain ⟨u, hu⟩ := htan y hpy
  obtain ⟨w, hw⟩ := htan z hpz
  change zorn p u = zorn y v at hu
  change zorn p w = zorn z v at hw
  have hc := commuting_lift_difference_mem B C X Y hComm v u w
    (by rw [hXv, hP, hu]) (by rw [hYv, hP, hw])
  have he := Submodule.sub_mem G (hZ u) (hY w)
  have h := Submodule.add_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right he)
  have hx : zorn z u - zorn y w ∈
      ((LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y)) ⊔ G := by
    convert h using 1
    abel
  refine ⟨_, hx, ?_⟩
  have hz := zorn_polarized_composition p z u
  have hy := zorn_polarized_composition p y w
  rw [hpz, zero_smul, hu] at hz
  rw [hpy, zero_smul, hw] at hy
  change zornLeft (zornConjugate p) (zorn z u - zorn y w) = v
  rw [map_sub]
  change zorn (zornConjugate p) (zorn z u) -
    zorn (zornConjugate p) (zorn y w) = v
  rw [eq_neg_of_add_eq_zero_left hz, eq_neg_of_add_eq_zero_left hy]
  have hpol := zorn_polarized_composition z y v
  rw [zornPolar_symm, hyz, one_smul] at hpol
  have hneg (a : Vec 8 R) : -a = a := by
    have htwo : a + a = 0 := by
      funext j
      change a j + a j = 0
      rw [← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left htwo).symm
  rw [sub_eq_add_neg, neg_neg, hneg]
  exact hpol

/-- If the lifted null kernel fills the hidden kernel, its tested vectors
lie in the conjugate images of the correction outputs. -/
theorem zorn_tangent_kernel_le_corrections [CharP R 2]
    (B : Vec 8 R →ₗ[R] L) (C : L →ₗ[R] Vec 8 R) (X Y : L →ₗ[R] L)
    (G : Submodule R (Vec 8 R)) {p y z : Vec 8 R}
    (hRange : (zornLeft (zornConjugate p)).ker ≤ (zornLeft p).range)
    (hFill : C.ker ≤ (zornLeft p).ker.map B)
    (hpy : zornPolar p y = 0) (hpz : zornPolar p z = 0) (hyz : zornPolar y z = 1)
    (hComm : Function.Commute X Y) (hP : ∀ u, C (B u) = zorn p u)
    (hY : ∀ u, zorn y u - C (X (B u)) ∈ G)
    (hZ : ∀ u, zorn z u - C (Y (B u)) ∈ G)
    {v : Vec 8 R} (hv : zorn p v = 0)
    (hXv : C (X (B v)) = zorn y v) (hYv : C (Y (B v)) = zorn z v) :
    v ∈ G.map (zornLeft (zornConjugate p)) := by
  let Q := zornLeft (zornConjugate p)
  have hbound (D : L →ₗ[R] L) (t : Vec 8 R) (hpt : zornPolar p t = 0)
      (hT : ∀ u, zorn t u - C (D (B u)) ∈ G) :
      (LinearMap.ker C).map (C.comp D) ≤ Q.ker ⊔ G := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hFill hk
    have hu0 : zorn p u = 0 := hu
    have hpol := zorn_polarized_composition p t u
    rw [hpt, zero_smul, hu0, zorn_zero_right, add_zero] at hpol
    refine Submodule.mem_sup.mpr
      ⟨zorn t u, hpol, -(zorn t u - C (D (B u))), G.neg_mem (hT u), ?_⟩
    change zorn t u + -(zorn t u - C (D (B u))) = C (D (B u))
    abel
  have hrec := zorn_tangent_lift_recover B C X Y G hRange hpy hpz hyz hComm hP hY hZ hv hXv hYv
  have hle : ((LinearMap.ker C).map (C.comp X) ⊔
      (LinearMap.ker C).map (C.comp Y)) ⊔ G ≤ Q.ker ⊔ G :=
    sup_le (sup_le (hbound X y hpy hY) (hbound Y z hpz hZ)) le_sup_right
  have h := Submodule.map_mono (f := Q) hle hrec
  have hker : Q.ker.map Q = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  rwa [Submodule.map_sup, hker, bot_sup_eq] at h

theorem zorn_sum_dyads {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 R) r) (x y : Vec 8 R) :
    zorn x y = ∑ i, (dot (d.a i) x * dot (d.b i) y) • d.c i := by
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  simp [Finset.sum_apply, mul_assoc]

/-- Input evaluations on the active labels, rescaled by the anchor slice. -/
def tangentLabelInput {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (p : Vec 8 R) (I : Finset (Fin r)) : Vec 8 R →ₗ[R] (I → R) :=
  LinearMap.pi fun i => dot (d.a i) p • dotLinear (d.b i)

/-- Output map of the active summands. -/
def tangentLabelOutput {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) : (I → R) →ₗ[R] Vec 8 R where
  toFun u := ∑ i : I, u i • d.c i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s u := by simp [smul_smul, Finset.smul_sum]

/-- Diagonal lift at a tangent direction, in the anchor normalization. -/
def tangentLabelLift {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) (w : I → Rˣ) (x : Vec 8 R) : (I → R) →ₗ[R] (I → R) :=
  LinearMap.pi fun i =>
    (dot (d.a i) x * (↑((w i)⁻¹) : R)) • LinearMap.proj i

theorem tangentLabelLift_commute {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) (w : I → Rˣ) (x y : Vec 8 R) :
    Function.Commute (tangentLabelLift d I w x) (tangentLabelLift d I w y) := by
  intro u
  funext i
  simp [tangentLabelLift, mul_left_comm, mul_comm, mul_assoc]

theorem tangentLabel_anchor {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) {p : Vec 8 R} (hp : ∀ j ∉ I, dot (d.a j) p = 0) (v : Vec 8 R) :
    tangentLabelOutput d I (tangentLabelInput d p I v) = zorn p v := by
  classical
  rw [zorn_sum_dyads d, ← Finset.sum_subset (Finset.subset_univ I)
    (fun j _ hj => by rw [hp j hj, zero_mul, zero_smul])]
  change (∑ i : I, (dot (d.a i) p * dot (d.b i) v) • d.c i) = _
  exact Finset.sum_coe_sort I (fun j => (dot (d.a j) p * dot (d.b j) v) • d.c j)

theorem tangentLabel_factor {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) (w : I → Rˣ) {p : Vec 8 R}
    (hw : ∀ i : I, (w i : R) = dot (d.a i) p) (x v : Vec 8 R) :
    tangentLabelOutput d I (tangentLabelLift d I w x (tangentLabelInput d p I v)) =
      ∑ j ∈ I, (dot (d.a j) x * dot (d.b j) v) • d.c j := by
  classical
  rw [← Finset.sum_coe_sort I]
  apply Finset.sum_congr rfl
  intro i _
  change ((dot (d.a i) x * ↑((w i)⁻¹)) * (dot (d.a i) p * dot (d.b i) v)) • d.c i =
    (dot (d.a i) x * dot (d.b i) v) • d.c i
  rw [← hw i, ← mul_assoc, mul_assoc (dot (d.a i) x), Units.inv_mul, mul_one]

theorem tangentLabel_error {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) (w : I → Rˣ) {p : Vec 8 R}
    (hw : ∀ i : I, (w i : R) = dot (d.a i) p) (x v : Vec 8 R) :
    zorn x v - tangentLabelOutput d I
        (tangentLabelLift d I w x (tangentLabelInput d p I v)) =
      ∑ j ∈ Iᶜ, (dot (d.a j) x * dot (d.b j) v) • d.c j := by
  classical
  rw [tangentLabel_factor d I w hw, zorn_sum_dyads d,
    ← Finset.sum_compl_add_sum I, add_sub_cancel_right]

end OctonionRank
