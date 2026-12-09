import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OctonionRank

open Module
open scoped Classical

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]

noncomputable def homogeneousExponentEquivSym (n : ℕ) :
    {d : σ →₀ ℕ // Finsupp.degree d = n} ≃ Sym σ n :=
  (Sym.equivNatSum σ n).symm

theorem homogeneous_polynomial_dimension (n : ℕ) :
    finrank F (MvPolynomial.homogeneousSubmodule σ F n) =
      (Fintype.card σ + n - 1).choose n := by
  let E := {d : σ →₀ ℕ // Finsupp.degree d = n}
  let e : E ≃ Sym σ n := homogeneousExponentEquivSym n
  let _ : Fintype E := Fintype.ofEquiv (Sym σ n) e.symm
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F) {d : σ →₀ ℕ | Finsupp.degree d = n}).finrank_eq]
  change finrank F (E →₀ F) = _
  rw [(Finsupp.linearEquivFunOnFinite F F E).finrank_eq,Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr e,Sym.card_sym_eq_choose]

theorem ternary_homogeneous_polynomial_dimension (n : ℕ) :
    finrank F (MvPolynomial.homogeneousSubmodule (Fin 3) F n) = (n+2).choose 2 := by
  rw [homogeneous_polynomial_dimension,Fintype.card_fin]
  have he : 3+n-1 = n+2 := by omega
  rw [he,← Nat.choose_symm (show n ≤ n+2 by omega)]
  congr 1
  omega

theorem binary_homogeneous_polynomial_dimension (n : ℕ) :
    finrank F (MvPolynomial.homogeneousSubmodule (Fin 2) F n) = n+1 := by
  rw [homogeneous_polynomial_dimension,Fintype.card_fin]
  have he : 2+n-1 = n+1 := by omega
  rw [he,← Nat.choose_symm (show n ≤ n+1 by omega)]
  have he' : n+1-n = 1 := by omega
  rw [he',Nat.choose_one_right]

noncomputable def homogeneousScalarBlock (n : ℕ) :
    (σ → MvPolynomial.homogeneousSubmodule σ F n) →ₗ[F] MvPolynomial.homogeneousSubmodule σ F (n+1) where
  toFun p := ⟨∑ i, MvPolynomial.X i * (p i).1,Submodule.sum_mem _ (fun i _ => by
    have h := MvPolynomial.homogeneousSubmodule_mul (σ := σ) (R := F) 1 n
    have hX := MvPolynomial.isHomogeneous_X (R := F) i
    simpa only [Nat.add_comm 1 n] using h (Submodule.mul_mem_mul hX (p i).2))⟩
  map_add' p q := Subtype.ext (by
    change (∑ i, MvPolynomial.X i * ((p i).1 + (q i).1)) =
      (∑ i, MvPolynomial.X i * (p i).1) + ∑ i, MvPolynomial.X i * (q i).1
    simp only [mul_add,Finset.sum_add_distrib])
  map_smul' s p := Subtype.ext (by
    change (∑ i, MvPolynomial.X i * (s • (p i).1)) = s • ∑ i, MvPolynomial.X i * (p i).1
    rw [Finset.smul_sum]
    simp only [mul_smul_comm])

set_option maxHeartbeats 700000 in
theorem homogeneous_scalar_block_surjective (n : ℕ) :
    Function.Surjective (homogeneousScalarBlock (F := F) (σ := σ) n) := by
  classical
  let H := MvPolynomial.homogeneousSubmodule σ F (n+1)
  let L := H.subtype.comp (homogeneousScalarBlock (F := F) (σ := σ) n)
  have hRange : H ≤ L.range := by
    change MvPolynomial.homogeneousSubmodule σ F (n+1) ≤ L.range
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    have hD : Finsupp.degree d = n+1 := hd
    have hPositive : ∃ i, d i ≠ 0 := by
      by_contra! h
      have hz : d = 0 := Finsupp.ext h
      rw [hz,map_zero] at hD
      omega
    obtain ⟨i,hi⟩ := hPositive
    let e := d - Finsupp.single i 1
    have hLe : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hSum : Finsupp.single i 1 + e = d := add_tsub_cancel_of_le hLe
    have he : Finsupp.degree e = n := by
      have h := congrArg Finsupp.degree hSum
      rw [map_add,Finsupp.degree_single,hD] at h
      omega
    let p : MvPolynomial.homogeneousSubmodule σ F n :=
      ⟨MvPolynomial.monomial e (1 : F),MvPolynomial.isHomogeneous_monomial 1 he⟩
    let q : σ → MvPolynomial.homogeneousSubmodule σ F n := Pi.single i p
    refine ⟨q,?_⟩
    change (∑ j, MvPolynomial.X j * (q j).1) =
      (AddMonoidAlgebra.single d (1 : F) : MvPolynomial σ F)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [q,Pi.single_eq_of_ne hj]) (by simp)]
    simp only [q,Pi.single_eq_same]
    change MvPolynomial.X i * MvPolynomial.monomial e 1 = MvPolynomial.monomial d 1
    rw [MvPolynomial.X,MvPolynomial.monomial_mul_monomial,hSum,one_mul]
  intro p
  obtain ⟨u,hu⟩ := hRange p.2
  exact ⟨u,Subtype.ext hu⟩

theorem ternary_scalar_block_kernel_dimension (n : ℕ) :
    finrank F (homogeneousScalarBlock (F := F) (σ := Fin 3) n).ker + (n+3).choose 2 =
      3 * (n+2).choose 2 := by
  have : Module.Finite F (MvPolynomial.homogeneousSubmodule (Fin 3) F n) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) F n)
  have h := (homogeneousScalarBlock (F := F) (σ := Fin 3) n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (homogeneous_scalar_block_surjective n),finrank_top,
    ternary_homogeneous_polynomial_dimension,Module.finrank_pi_fintype] at h
  rw [show n+1+2 = n+3 by omega,add_comm ((n+3).choose 2)] at h
  simpa [ternary_homogeneous_polynomial_dimension,nsmul_eq_mul] using h

end OctonionRank
