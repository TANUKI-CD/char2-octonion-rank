import OctonionRank.LowerBound.SingularSixCircuitGaleDegrees

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]

theorem finrank_quotient_antitone {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {U V : Submodule F M} (h : U ≤ V) : finrank F (M ⧸ V) ≤ finrank F (M ⧸ U) := by
  have h1 := Submodule.finrank_quotient_add_finrank U
  have h2 := Submodule.finrank_quotient_add_finrank V
  have h3 := Submodule.finrank_mono h
  omega

/-- Every value of the row pairing of a row vanishing to order `s` at the points vanishes there to
the same orders. -/
theorem rowPairing_range_le_jetVanishing {η : Type*} [Fintype η] (n d : ℕ)
    (row : η → homogeneousSubmodule (Fin 3) F d) (Xs : Finset (Fin 3 → F))
    (P : ∀ x : Xs, PointFrame x.1) (s : Xs → ℕ)
    (hrow : ∀ x : Xs, ∀ k, VanishesToOrder x.1 (P x).a (P x).b (row k).1 (s x)) :
    LinearMap.range (homogeneousRowPairing n d row) ≤ jetVanishingSubspace (n+d) Xs P s := by
  rintro _ ⟨v,rfl⟩ x
  change HighOrder (chartAt x.1 (P x).a (P x).b (homogeneousRowPairing n d row v).1) (s x)
  rw [homogeneous_row_pairing_apply,map_sum]
  apply highOrder_sum
  intro k _
  rw [map_mul,mul_comm]
  exact highOrder_mul_left (hrow x k)

/-- Jet charges at finitely many points are bounded by the quotient bound for large degree. -/
theorem gale_jet_charge_bound {η : Type*} [Fintype η] (d : ℕ)
    (row : η → homogeneousSubmodule (Fin 3) F d) (Xs : Finset (Fin 3 → F))
    (P : ∀ x : Xs, PointFrame x.1) (hNP : ∀ x y : Xs, x ≠ y → ∀ c : F, x.1 ≠ c • y.1) (s : Xs → ℕ)
    (hrow : ∀ x : Xs, ∀ k, VanishesToOrder x.1 (P x).a (P x).b (row k).1 (s x))
    (hQuot : ∀ n, 1 ≤ n → 2 * homogeneousRowQuotientDimension (n+1) d row ≤ d * d + d + 2) :
    2 * ∑ x, (s x + 1).choose 2 ≤ d * d + d + 2 := by
  let n := ∑ x, s x + 1
  have hFin : Module.Finite F (homogeneousSubmodule (Fin 3) F (n+1+d)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F _)
  have hJ := jet_codim_lower (n+1+d) Xs P s hNP (by omega)
  have hle := finrank_quotient_antitone
    (rowPairing_range_le_jetVanishing (n+1) d row Xs P s hrow)
  have hq := hQuot n (by omega)
  unfold homogeneousRowQuotientDimension at hq
  omega

variable {ι κ τ η β γ : Type*} [Fintype ι] [Fintype κ]
  [Fintype τ] [Fintype η] [Fintype β] [Fintype γ]

/-- The pole-arrangement charge bound for a rank-one Gale factorization: at any finite set of
pairwise non-proportional points, base orders exist whose sums dominate the pole multiplicities
minus one and whose jet counts are bounded by the two quotient bounds. -/
theorem gale_pole_charge_bound [Infinite F] (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (hLin : ∀ j, ((ell j).1).IsHomogeneous 1) (hEll : ∀ j, (ell j).1 ≠ 0)
    (G : Matrix τ ι F) (Fm : Matrix ι η F)
    (h : MvPolynomial (Fin 3) F) (f : τ → MvPolynomial (Fin 3) F) (q : η → MvPolynomial (Fin 3) F)
    (df dq : ℕ) (hf : ∀ t, (f t).IsHomogeneous df) (hq : ∀ k, (q k).IsHomogeneous dq)
    (hEq : ∀ t k, galeClearedMatrix g (fun j => (ell j).1) G Fm t k = h * f t * q k)
    (c0 : F) (hc0 : c0 ≠ 0)
    (hh : h = MvPolynomial.C c0 *
      ∏ j ∈ Finset.univ.filter (fun j => galeGroupResidue g G Fm j = 0), (ell j).1)
    (hQq : ∀ n, 1 ≤ n → 2 * homogeneousRowQuotientDimension (n+1) dq (fun k => ⟨q k,hq k⟩) ≤
      dq * dq + dq + 2)
    (hQf : ∀ n, 1 ≤ n → 2 * homogeneousRowQuotientDimension (n+1) df (fun t => ⟨f t,hf t⟩) ≤
      df * df + df + 2)
    (Xs : Finset (Fin 3 → F)) (hX0 : ∀ x ∈ Xs, x ≠ 0)
    (hNP : ∀ x ∈ Xs, ∀ y ∈ Xs, x ≠ y → ∀ c : F, x ≠ c • y) :
    ∃ sq sf : Xs → ℕ,
      (∀ x : Xs, (Finset.univ.filter (fun j => galeGroupResidue g G Fm j ≠ 0 ∧
        MvPolynomial.eval x.1 (ell j).1 = 0)).card ≤ sf x + sq x + 1) ∧
      2 * ∑ x, (sq x + 1).choose 2 ≤ dq * dq + dq + 2 ∧
      2 * ∑ x, (sf x + 1).choose 2 ≤ df * df + df + 2 := by
  have hP (x : Xs) : Nonempty (PointFrame x.1) := exists_pointFrame x.1 (hX0 x.1 x.2)
  let P (x : Xs) : PointFrame x.1 := Classical.choice (hP x)
  have hNP' : ∀ x y : Xs, x ≠ y → ∀ c : F, x.1 ≠ c • y.1 :=
    fun x y hxy c => hNP x.1 x.2 y.1 y.2 (fun e => hxy (Subtype.ext e)) c
  have hG3 (x : Xs) := gale_pointwise_orders g (fun j => (ell j).1) hLin hEll G Fm h f q hEq
    (Finset.univ.filter (fun j => galeGroupResidue g G Fm j = 0)) c0 hc0 hh x.1 (P x)
  choose sf sq hsf hsq hcount using hG3
  refine ⟨sq,sf,fun x => ?_,?_,?_⟩
  · have := hcount x
    convert this using 2
    ext j
    simp
  · exact gale_jet_charge_bound dq (fun k => ⟨q k,hq k⟩) Xs P hNP' sq (fun x k => hsq x k) hQq
  · exact gale_jet_charge_bound df (fun t => ⟨f t,hf t⟩) Xs P hNP' sf (fun x t => hsf x t) hQf

end OctonionRank
