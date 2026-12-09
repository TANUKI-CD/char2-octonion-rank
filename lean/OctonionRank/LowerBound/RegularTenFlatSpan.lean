import OctonionRank.LowerBound.RegularTenFlatSide
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two

/-! The dyad span of one side and the four-label rule. Every subspace of `4 × 4`
matrices that contains the alternating matrices and four of the ten dyads contains all
ten. The same holds for the polar parts `M + Mᵀ` of the dyads in any subspace. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The projected dyad of a label. -/
def RegularSide.dyad (s : RegularSide F) (t : Fin 10) : Matrix (Fin 4) (Fin 4) F :=
  fun i j => s.x t i * s.y t j

/-- The alternating matrices as a subspace. -/
def altSubmodule (F : Type*) [Field F] : Submodule F (Matrix (Fin 4) (Fin 4) F) where
  carrier := {M | IsAltMatrix M}
  add_mem' {M N} hM hN := ⟨fun i => by simp [hM.1 i, hN.1 i],
    fun i j => by simp [hM.2 i j, hN.2 i j]⟩
  zero_mem' := ⟨fun i => rfl, fun i j => rfl⟩
  smul_mem' c M hM := ⟨fun i => by simp [hM.1 i], fun i j => by simp [hM.2 i j]⟩

theorem mem_altSubmodule (M : Matrix (Fin 4) (Fin 4) F) : M ∈ altSubmodule F ↔ IsAltMatrix M :=
  Iff.rfl

namespace RegularSide

variable (s : RegularSide F)

/-- A linear functional on matrices along the six-space. -/
theorem functional_A (f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F) (v : Vec 6 F) :
    f (s.A v) = ∑ t, dot (s.α t) v * f (s.dyad t) := by
  have hA : s.A v = ∑ t, dot (s.α t) v • s.dyad t := by
    ext i j
    rw [← s.sum]
    simp [dyad, Matrix.sum_apply, mul_assoc]
  rw [hA, map_sum]
  simp [map_smul]

/-- A functional killing the alternating matrices and four dyads kills all ten dyads. -/
theorem functional_eq_zero_of_four (f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F)
    (hf : ∀ M, IsAltMatrix M → f M = 0) (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, f (s.dyad t) = 0) (t : Fin 10) : f (s.dyad t) = 0 := by
  have h := s.relation_eq_zero (fun t => f (s.dyad t))
    (fun v => by
      rw [← hf (s.A v) (s.alt v), functional_A]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _) S hS hz
  exact congrFun h t

/-- A functional nonzero on an alternating matrix is nonzero on some dyad. -/
theorem exists_functional_dyad_ne_zero (f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F)
    {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) (hf : f M ≠ 0) :
    ∃ t, f (s.dyad t) ≠ 0 := by
  obtain ⟨v, rfl⟩ := s.onto M hM
  by_contra! h
  apply hf
  rw [functional_A]
  exact Finset.sum_eq_zero fun t _ => by rw [h t, mul_zero]

/-- The four-label rule for subspaces containing the alternating matrices. -/
theorem dyad_mem_of_four (V : Submodule F (Matrix (Fin 4) (Fin 4) F))
    (hV : altSubmodule F ≤ V) (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, s.dyad t ∈ V) (t : Fin 10) : s.dyad t ∈ V := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  exact s.functional_eq_zero_of_four f (fun M hM => hf M (hV hM)) S hS
    (fun u hu => hf _ (hz u hu)) t

/-- The polar part `M + Mᵀ` of a matrix. -/
def polarPart : Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun M := M + M.transpose
  map_add' M N := by rw [Matrix.transpose_add]; abel
  map_smul' c M := by simp [Matrix.transpose_smul, smul_add]

theorem polarPart_apply (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4) :
    polarPart M i j = M i j + M j i := rfl

theorem polarPart_alt [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    polarPart M = 0 := by
  ext i j
  rw [polarPart_apply, hM.2 i j, CharTwo.add_self_eq_zero]
  rfl

/-- The four-label rule for polar parts: a subspace containing four polar parts contains
all ten. -/
theorem polar_mem_of_four [CharP F 2] (V : Submodule F (Matrix (Fin 4) (Fin 4) F))
    (S : Finset (Fin 10)) (hS : S.card = 4) (hz : ∀ t ∈ S, polarPart (s.dyad t) ∈ V)
    (t : Fin 10) : polarPart (s.dyad t) ∈ V := by
  have h := s.dyad_mem_of_four (V.comap polarPart) (fun M hM => by
      rw [Submodule.mem_comap, polarPart_alt hM]; exact V.zero_mem) S hS hz t
  exact h

end RegularSide

end OctonionRank
