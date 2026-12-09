import OctonionRank.LowerBound.RegularTenFlatData
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Basic

/-! One off-diagonal side of a regular ten-label flat: ten projected dyads whose
combinations along a six-dimensional coefficient space are all alternating matrices.
We record the two basic consequences used throughout. A linear functional on
`4 × 4` matrices that is nonzero on some alternating matrix is nonzero on some dyad.
A combination vector annihilated by all six-dimensional evaluations, with four zero
entries, vanishes. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Alternating `4 × 4` matrices in characteristic two: symmetric with zero diagonal. -/
def IsAltMatrix (M : Matrix (Fin 4) (Fin 4) F) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, M i j = M j i

/-- One side of the paired off-diagonal data. -/
structure RegularSide (F : Type*) [Field F] where
  α : Fin 10 → Vec 6 F
  x : Fin 10 → Vec 4 F
  y : Fin 10 → Vec 4 F
  A : Vec 6 F → Matrix (Fin 4) (Fin 4) F
  sum : ∀ (v : Vec 6 F) (i j : Fin 4), ∑ t, dot (α t) v * x t i * y t j = A v i j
  alt : ∀ v, IsAltMatrix (A v)
  onto : ∀ M : Matrix (Fin 4) (Fin 4) F, IsAltMatrix M → ∃ v, A v = M
  six : ∀ S : Finset (Fin 10), S.card = 6 → ∀ v : Vec 6 F, (∀ t ∈ S, dot (α t) v = 0) → v = 0

/-- Pairing of a matrix with a coefficient matrix. -/
def matrixPairing (Φ M : Matrix (Fin 4) (Fin 4) F) : F := ∑ i, ∑ j, Φ i j * M i j

theorem matrixPairing_dyad (Φ : Matrix (Fin 4) (Fin 4) F) (x y : Vec 4 F) :
    matrixPairing Φ (fun i j => x i * y j) = ∑ i, ∑ j, Φ i j * x i * y j := by
  simp only [matrixPairing, mul_assoc]

namespace RegularSide

variable (s : RegularSide F)

/-- Evaluation of a functional along the six-space is the combination of its values on
the dyads. -/
theorem pairing_A (Φ : Matrix (Fin 4) (Fin 4) F) (v : Vec 6 F) :
    matrixPairing Φ (s.A v) = ∑ t, dot (s.α t) v * matrixPairing Φ (fun i j => s.x t i * s.y t j) := by
  have h (i j : Fin 4) : Φ i j * s.A v i j =
      ∑ t, dot (s.α t) v * (Φ i j * (s.x t i * s.y t j)) := by
    rw [← s.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [matrixPairing, h, Finset.mul_sum]
  calc _ = ∑ i, ∑ t, ∑ j, dot (s.α t) v * (Φ i j * (s.x t i * s.y t j)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- A functional nonzero on some alternating matrix is nonzero on some dyad. -/
theorem exists_dyad_pairing_ne_zero (Φ : Matrix (Fin 4) (Fin 4) F)
    {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (hΦ : matrixPairing Φ M ≠ 0) :
    ∃ t, matrixPairing Φ (fun i j => s.x t i * s.y t j) ≠ 0 := by
  obtain ⟨v, rfl⟩ := s.onto M hM
  by_contra! h
  apply hΦ
  rw [pairing_A]
  exact Finset.sum_eq_zero fun t _ => by rw [h t, mul_zero]

/-- Six evaluations on complementary labels determine every coefficient. -/
theorem exists_dual_evaluation (S : Finset (Fin 10)) (hS : S.card = 6) (t₀ : Fin 10)
    (ht₀ : t₀ ∈ S) : ∃ v : Vec 6 F, ∀ t ∈ S, dot (s.α t) v = if t = t₀ then 1 else 0 := by
  classical
  let L : Vec 6 F →ₗ[F] (↥S → F) :=
    { toFun := fun v t => dot (s.α t.1) v
      map_add' := fun v w => by funext t; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext t
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hInj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact s.six S hS v fun t ht => congrFun hv ⟨t, ht⟩
  have hDim : finrank F (Vec 6 F) = finrank F (↥S → F) := by
    simp [Module.finrank_fintype_fun_eq_card, hS]
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  obtain ⟨v, hv⟩ := hSurj (fun t => if t.1 = t₀ then 1 else 0)
  exact ⟨v, fun t ht => congrFun hv ⟨t, ht⟩⟩

/-- A coefficient vector annihilating every evaluation and vanishing on four labels
vanishes. -/
theorem relation_eq_zero (g : Fin 10 → F) (hg : ∀ v : Vec 6 F, ∑ t, g t * dot (s.α t) v = 0)
    (S : Finset (Fin 10)) (hS : S.card = 4) (hz : ∀ t ∈ S, g t = 0) : g = 0 := by
  classical
  funext t₀
  by_cases ht₀ : t₀ ∈ S
  · exact hz t₀ ht₀
  have hc : (Finset.univ \ S).card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨v, hv⟩ := s.exists_dual_evaluation (Finset.univ \ S) hc t₀
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht₀⟩)
  have h := hg v
  rw [Finset.sum_eq_single t₀] at h
  · rw [hv t₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht₀⟩), if_pos rfl, mul_one] at h
    exact h
  · intro t _ htt
    by_cases htS : t ∈ S
    · rw [hz t htS, zero_mul]
    · rw [hv t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩), if_neg htt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ t₀) h

/-- A functional vanishing on all alternating matrices and on four dyads vanishes on all
ten dyads. -/
theorem pairing_eq_zero_of_four (Φ : Matrix (Fin 4) (Fin 4) F)
    (hΦ : ∀ M, IsAltMatrix M → matrixPairing Φ M = 0) (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, matrixPairing Φ (fun i j => s.x t i * s.y t j) = 0) (t : Fin 10) :
    matrixPairing Φ (fun i j => s.x t i * s.y t j) = 0 := by
  have h := s.relation_eq_zero (fun t => matrixPairing Φ (fun i j => s.x t i * s.y t j))
    (fun v => by
      rw [← hΦ (s.A v) (s.alt v), pairing_A]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _) S hS hz
  exact congrFun h t

end RegularSide

end OctonionRank
