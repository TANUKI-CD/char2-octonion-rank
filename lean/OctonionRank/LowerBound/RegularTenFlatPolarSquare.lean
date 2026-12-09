import OctonionRank.LowerBound.RegularTenFlatPolarBasic
import Mathlib.Algebra.Polynomial.Roots

/-! Preparatory lemmas for the case of complementary polar planes with a three-dimensional
polar span and independent dyads; the contradiction `complementary_three_false` is in
`RegularTenFlatPolarSquareFinal`. The argument:
The mixed-block functional kills all nonsquare dyads, so a single square label `t₀`
remains. In an affine chart of the conic, the nonsquare labels give eight or more distinct
parameters `μ`. Their diagonals are determined up to a multiple of the square diagonal.
Eliminating that multiple gives a polynomial of degree at most five in `μ`, which must
vanish. Since the square factor lies in no plane of the family, the two eliminated equations
are coprime. The multiple is then a linear function of `μ`, and four labels become
dependent modulo the alternating matrices. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

namespace RegularSide

variable (s : RegularSide F)

/-- With a three-dimensional polar span and a square label, the polar kernel of the dyad
span is spanned by the alternating matrices and that square dyad. -/
theorem polar_ker_mem_of_square [CharP F 2] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (h3 : finrank F s.polarSpan = 3) {t₀ : Fin 10} (hsq : polarPart (s.dyad t₀) = 0)
    {M : Matrix (Fin 4) (Fin 4) F} (hM : M ∈ s.dyadSpan) (hp : polarPart M = 0) :
    ∃ c : F, M - c • s.dyad t₀ ∈ altSubmodule F := by
  have hnot0 : s.dyad t₀ ∉ altSubmodule F := dyadMatrix_not_alt (hx t₀) (hy t₀)
  by_cases hmem : M ∈ altSubmodule F ⊔ Submodule.span F {s.dyad t₀}
  · obtain ⟨A, hA, N, hN, hAN⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    exact ⟨c, by rw [← hAN, add_sub_cancel_right]; exact hA⟩
  · exfalso
    let K := (altSubmodule F ⊔ Submodule.span F {s.dyad t₀}) ⊔ Submodule.span F {M}
    have hKdim : finrank F K = 8 := by
      rw [Submodule.finrank_sup_span_singleton hmem, Submodule.finrank_sup_span_singleton hnot0,
        finrank_altSubmodule]
    have hK : K ≤ s.dyadSpan := sup_le (sup_le s.alt_le_dyadSpan
      (Submodule.span_le.mpr (by rintro _ rfl; exact Submodule.subset_span ⟨t₀, rfl⟩)))
      (Submodule.span_le.mpr (by rintro _ rfl; exact hM))
    have hpK : ∀ N ∈ K, polarPart N = 0 := by
      intro N hN
      have : K ≤ LinearMap.ker (polarPart (F := F)) :=
        sup_le (sup_le (fun N hN => polarPart_alt hN)
          (Submodule.span_le.mpr (by rintro _ rfl; exact hsq)))
          (Submodule.span_le.mpr (by rintro _ rfl; exact hp))
      exact this hN
    have := s.finrank_polarSpan_le_of_ker hind K hK hpK
    omega

theorem sum_three_labels {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) {u v w : Fin 10}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (h : ∀ x, x ≠ u → x ≠ v → x ≠ w → f x = 0) :
    ∑ x, f x = f u + f v + f w := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {u, v, w}) (fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2.1 hx.2.2)]
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton, add_assoc]

/-- Three dyads with a nonzero coefficient on the first are independent modulo the
alternating matrices. -/
theorem dyad_three_alt_false (hind : LinearIndependent F s.dyad) {u v w : Fin 10}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (α β γ : F) (hα : α ≠ 0)
    (h : α • s.dyad u + β • s.dyad v + γ • s.dyad w ∈ altSubmodule F) : False := by
  classical
  let g : Fin 10 → F := fun x => if x = u then α else if x = v then β else if x = w then γ else 0
  have hsum : ∑ x, g x • s.dyad x = α • s.dyad u + β • s.dyad v + γ • s.dyad w := by
    rw [sum_three_labels _ huv huw hvw (fun x hxu hxv hxw => by simp [g, hxu, hxv, hxw])]
    simp [g, huv.symm, huw.symm, hvw.symm]
  have hg := s.coeff_eq_zero_of_alt_four hind g (hsum ▸ h) {u, v, w}
    ((Finset.card_le_three).trans (by norm_num)) (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [g, hx.1, hx.2.1, hx.2.2])
  have := congrFun hg u
  simp [g] at this
  exact hα this

/-- Two nonsquare labels with proportional polar parts, together with the square label,
are impossible. -/
theorem polar_proportional_false [CharP F 2] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (h3 : finrank F s.polarSpan = 3) {t₀ u v : Fin 10} (hsq : polarPart (s.dyad t₀) = 0)
    (hu : u ≠ t₀) (hv : v ≠ t₀) (huv : u ≠ v) (κ : F)
    (hκ : polarPart (s.dyad u) = κ • polarPart (s.dyad v)) : False := by
  have hM : s.dyad u - κ • s.dyad v ∈ s.dyadSpan := Submodule.sub_mem _
    (Submodule.subset_span ⟨u, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩))
  have hp : polarPart (s.dyad u - κ • s.dyad v) = 0 := by
    rw [map_sub, map_smul, hκ, sub_self]
  obtain ⟨c, hc⟩ := s.polar_ker_mem_of_square hind hx hy h3 hsq hM hp
  apply s.dyad_three_alt_false hind huv hu hv 1 (-κ) (-c) one_ne_zero
  convert hc using 1
  simp only [one_smul, neg_smul, sub_eq_add_neg]

end RegularSide

end OctonionRank
