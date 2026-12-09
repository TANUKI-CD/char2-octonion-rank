import OctonionRank.Reductions.ScalarTransport
import OctonionRank.Results.CharacteristicTwoUpper
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz

namespace OctonionRank

open scoped BigOperators
open MvPolynomial

variable {k L K : Type*} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
variable {m n p r : ℕ}

/-- Each variable specifies a label, a mode, and a coordinate in that mode. -/
abbrev DecompositionVariable (m n p r : ℕ) := Fin r × (Fin m ⊕ Fin n ⊕ Fin p)

noncomputable def coefficientEquation (T : Tensor m n p k) (r : ℕ)
    (i : Fin m) (j : Fin n) (o : Fin p) :
    MvPolynomial (DecompositionVariable m n p r) k :=
  (∑ t : Fin r, X (t, .inl i) * X (t, .inr (.inl j)) * X (t, .inr (.inr o))) -
    C (T i j o)

noncomputable def coefficientIdeal (T : Tensor m n p k) (r : ℕ) :
    Ideal (MvPolynomial (DecompositionVariable m n p r) k) :=
  Ideal.span (Set.range fun v : Fin m × Fin n × Fin p =>
    coefficientEquation T r v.1 v.2.1 v.2.2)

theorem mem_zeroLocus_coefficientIdeal (T : Tensor m n p k)
    (x : DecompositionVariable m n p r → L) :
    x ∈ zeroLocus L (coefficientIdeal T r) ↔
      ∀ i j o, algebraMap k L (T i j o) =
        ∑ t : Fin r, x (t, .inl i) * x (t, .inr (.inl j)) * x (t, .inr (.inr o)) := by
  rw [coefficientIdeal, zeroLocus_span]
  constructor
  · intro h i j o
    have he := h (coefficientEquation T r i j o) ⟨(i, j, o), rfl⟩
    simp only [coefficientEquation, map_sub, map_sum, map_mul, aeval_X, aeval_C,
      sub_eq_zero] at he
    exact he.symm
  · intro h f hf
    obtain ⟨⟨i, j, o⟩, rfl⟩ := hf
    simp [coefficientEquation, ← h i j o]

/-- Solvability in one extension implies solvability in any algebraically closed extension
of the coefficient field. There are no nonvanishing constraints on the factor variables. -/
theorem hasDecomposition_over_algebraicallyClosed [IsAlgClosed K] (T : Tensor m n p k)
    (h : HasDecomposition (mapTensor (algebraMap k L) T) r) :
    HasDecomposition (mapTensor (algebraMap k K) T) r := by
  obtain ⟨d⟩ := h
  let x : DecompositionVariable m n p r → L
    | (t, .inl i) => d.a t i
    | (t, .inr (.inl j)) => d.b t j
    | (t, .inr (.inr o)) => d.c t o
  have hx : x ∈ zeroLocus L (coefficientIdeal T r) :=
    (mem_zeroLocus_coefficientIdeal T x).2 d.coefficients
  have hProper : coefficientIdeal T r ≠ ⊤ := by
    intro ht
    rw [ht, zeroLocus_top] at hx
    exact hx
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hProper
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hy' : y ∈ zeroLocus K (coefficientIdeal T r) := by
    intro f hf
    have hfM := hle hf
    rw [hy] at hfM
    exact (mem_vanishingIdeal_singleton_iff y f).1 hfM
  exact ⟨{
    a := fun t i => y (t, .inl i)
    b := fun t j => y (t, .inr (.inl j))
    c := fun t o => y (t, .inr (.inr o))
    coefficients := (mem_zeroLocus_coefficientIdeal T y).1 hy'
  }⟩

theorem mapTensor_zornTensor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapTensor f (zornTensor : Tensor 8 8 8 R) = (zornTensor : Tensor 8 8 8 S) := by
  funext i j o
  exact map_zornTensor f i j o

theorem zorn_decomposition_over_binary_closure {F : Type*} [Field F] [CharP F 2]
    (h : HasDecomposition (zornTensor : Tensor 8 8 8 F) r) :
    HasDecomposition (zornTensor : Tensor 8 8 8 (AlgebraicClosure (ZMod 2))) r := by
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  rw [← mapTensor_zornTensor (algebraMap (ZMod 2) F)] at h
  rw [← mapTensor_zornTensor (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))]
  exact hasDecomposition_over_algebraicallyClosed _ h

/-- The lower-bound task reduces to excluding exactly eighteen labels over the binary closure. -/
theorem rank_eq_19_characteristicTwo_of_no_eighteen
    (h : ¬ HasDecomposition (zornTensor : Tensor 8 8 8 (AlgebraicClosure (ZMod 2))) 18)
    {F : Type*} [Field F] [CharP F 2] :
    tensorRank (zornTensor : Tensor 8 8 8 F) = 19 := by
  apply le_antisymm rank_le_19_characteristicTwo
  by_contra! hlt
  let T : Tensor 8 8 8 F := zornTensor
  obtain ⟨d⟩ := rank_hasDecomposition T
  have hle : tensorRank T ≤ 18 := by
    change tensorRank T < 19 at hlt
    omega
  let s := 18 - tensorRank T
  have hlen : tensorRank T + s = 18 := Nat.add_sub_of_le hle
  have hpad : HasDecomposition T (tensorRank T + s) := by
    refine ⟨{
      a := Fin.addCases d.a (fun _ => 0)
      b := Fin.addCases d.b (fun _ => 0)
      c := Fin.addCases d.c (fun _ => 0)
      coefficients := ?_
    }⟩
    intro i j o
    rw [Fin.sum_univ_add]
    simpa using d.coefficients i j o
  rw [hlen] at hpad
  exact h (zorn_decomposition_over_binary_closure hpad)

end OctonionRank
