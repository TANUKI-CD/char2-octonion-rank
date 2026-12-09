import OctonionRank.Reductions.AlgebraicallyClosed
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Polynomial.Basic

/-! The affine secant cone of the Segre variety is the zero locus of the
kernel of substitution of the generic sum of pure tensors. This definition
works over finite coefficient fields as well. -/

namespace OctonionRank

open MvPolynomial

abbrev TensorCoordinate (m n p : ℕ) := Fin m × Fin n × Fin p

def tensorCoordinates {R : Type*} {m n p : ℕ} (T : Tensor m n p R)
    (i : TensorCoordinate m n p) : R := T i.1 i.2.1 i.2.2

noncomputable def genericDecomposition {F : Type*} [CommRing F] (m n p r : ℕ)
    (i : TensorCoordinate m n p) : MvPolynomial (DecompositionVariable m n p r) F :=
  ∑ t, X (t, .inl i.1) * X (t, .inr (.inl i.2.1)) * X (t, .inr (.inr i.2.2))

def BorderRankLE {F : Type*} [Field F] {m n p : ℕ} (T : Tensor m n p F) (r : ℕ) : Prop :=
  ∀ f : MvPolynomial (TensorCoordinate m n p) F,
    bind₁ (genericDecomposition m n p r) f = 0 → MvPolynomial.eval (tensorCoordinates T) f = 0

theorem secant_equation_of_decomposition {F L : Type*} [Field F] [Field L]
    (φ : F →+* L) {m n p r : ℕ} {T : Tensor m n p L} (d : Decomposition T r)
    {f : MvPolynomial (TensorCoordinate m n p) F}
    (hf : bind₁ (genericDecomposition m n p r) f = 0) :
    eval₂Hom φ (tensorCoordinates T) f = 0 := by
  let w : DecompositionVariable m n p r → L
    | (t, .inl i) => d.a t i
    | (t, .inr (.inl j)) => d.b t j
    | (t, .inr (.inr k)) => d.c t k
  have h := congrArg (eval₂Hom φ w) hf
  rw [eval₂Hom_bind₁, map_zero] at h
  have he : (fun i => eval₂Hom φ w (genericDecomposition m n p r i)) = tensorCoordinates T := by
    funext i
    simp only [genericDecomposition, map_sum, map_mul, eval₂Hom_X']
    exact (d.coefficients i.1 i.2.1 i.2.2).symm
  rwa [he] at h

theorem borderRankLE_of_decomposition {F : Type*} [Field F]
    {m n p r : ℕ} {T : Tensor m n p F} (d : Decomposition T r) : BorderRankLE T r :=
  fun _ hf => secant_equation_of_decomposition (RingHom.id F) d hf

/-- A decomposition over a field containing the coefficient ring of a regular
family bounds the border rank of every specialization of the family. -/
theorem borderRankLE_of_specialization {F R L : Type*} [Field F] [CommRing R] [Field L]
    (ι : F →+* R) (s : R →+* F) (hs : s.comp ι = RingHom.id F)
    (φ : R →+* L) (hφ : Function.Injective φ) {m n p r : ℕ} (Q : Tensor m n p R)
    (d : Decomposition (fun i j k => φ (Q i j k)) r) :
    BorderRankLE (fun i j k => s (Q i j k)) r := by
  intro f hf
  have hQ : eval₂Hom ι (tensorCoordinates Q) f = 0 := by
    apply hφ
    rw [map_zero, map_eval₂Hom]
    exact secant_equation_of_decomposition (φ.comp ι) d hf
  have h := congrArg s hQ
  rw [map_eval₂Hom, hs, map_zero] at h
  exact h

end OctonionRank
