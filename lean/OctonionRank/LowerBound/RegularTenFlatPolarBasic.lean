import OctonionRank.LowerBound.RegularTenFlatIndependent

/-! Basic facts for one side once its ten dyads are independent. A combination of at
most four dyads is alternating only when it is trivial. The polar span has dimension at
most four. A four-dimensional polar span has no square label, and a three-dimensional one has
at most one. A
four-dimensional space of alternating matrices contains a matrix of nonzero Pfaffian. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The Pfaffian of an alternating `4 × 4` matrix in characteristic two. -/
def altPf (M : Matrix (Fin 4) (Fin 4) F) : F := M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2

theorem altPf_polarPart_dyad [CharP F 2] (u v : Vec 4 F) :
    altPf (RegularSide.polarPart (dyadMatrix u v)) = 0 := polarPart_plucker u v

/-- Polar form of the Pfaffian in the coordinates `(01,02,03,12,13,23)`. -/
def pfPolarForm : LinearMap.BilinForm F (Fin 6 → F) :=
  LinearMap.mk₂ F (fun u v => u 0 * v 5 + u 5 * v 0 + u 1 * v 4 + u 4 * v 1 + u 2 * v 3 + u 3 * v 2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem pfPolarForm_nondegenerate : (pfPolarForm (F := F)).Nondegenerate := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · funext i
    have h0 := hu (Pi.single 5 1); have h1 := hu (Pi.single 4 1); have h2 := hu (Pi.single 3 1)
    have h3 := hu (Pi.single 2 1); have h4 := hu (Pi.single 1 1); have h5 := hu (Pi.single 0 1)
    simp [pfPolarForm] at h0 h1 h2 h3 h4 h5
    fin_cases i <;> simpa
  · funext i
    have h0 := hu (Pi.single 5 1); have h1 := hu (Pi.single 4 1); have h2 := hu (Pi.single 3 1)
    have h3 := hu (Pi.single 2 1); have h4 := hu (Pi.single 1 1); have h5 := hu (Pi.single 0 1)
    simp [pfPolarForm] at h0 h1 h2 h3 h4 h5
    fin_cases i <;> simpa

/-- Coordinates of a matrix used for the Pfaffian. -/
def pfCoordinates : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 6 → F) where
  toFun M := ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]
  map_add' M N := by funext i; fin_cases i <;> rfl
  map_smul' c M := by funext i; fin_cases i <;> rfl

/-- A space of alternating matrices on which the Pfaffian vanishes has dimension at most
three. -/
theorem finrank_le_three_of_altPf_zero [CharP F 2] (V : Submodule F (Matrix (Fin 4) (Fin 4) F))
    (hV : V ≤ altSubmodule F) (hpf : ∀ M ∈ V, altPf M = 0) : finrank F V ≤ 3 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let f := (pfCoordinates (F := F)).domRestrict V
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have hz := congrFun hM
    have hA := hV M.2
    apply Subtype.ext
    have e (k : Fin 6) := hz k
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
    simp [f, pfCoordinates] at e0 e1 e2 e3 e4 e5
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp_all [hA.1, hA.2 1 0, hA.2 2 0, hA.2 3 0, hA.2 2 1, hA.2 3 1, hA.2 3 2]
  have hdim : finrank F (LinearMap.range f) = finrank F V := LinearMap.finrank_range_of_inj hinj
  let Vc := LinearMap.range f
  have hiso : Vc ≤ (pfPolarForm (F := F)).orthogonal Vc := by
    rintro _ ⟨M, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨N, rfl⟩
    change pfPolarForm (pfCoordinates N.1) (pfCoordinates M.1) = 0
    have hN := hpf N.1 N.2
    have hM := hpf M.1 M.2
    have hNM := hpf (N.1 + M.1) (V.add_mem N.2 M.2)
    simp only [altPf, Matrix.add_apply] at hN hM hNM
    simp only [pfPolarForm, pfCoordinates, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp
    linear_combination hNM - hN - hM
  have hdim' : finrank F Vc = finrank F V := hdim
  have h1 := Submodule.finrank_mono hiso
  rw [LinearMap.BilinForm.finrank_orthogonal pfPolarForm_nondegenerate] at h1
  simp at h1
  omega

namespace RegularSide

variable (s : RegularSide F)

/-- A combination of the dyads lying in the alternating matrices with at least six vanishing
coefficients is trivial. -/
theorem coeff_eq_zero_of_alt (hind : LinearIndependent F s.dyad) (c : Fin 10 → F)
    (hc : ∑ t, c t • s.dyad t ∈ altSubmodule F) (S : Finset (Fin 10)) (hS : S.card = 6)
    (hz : ∀ t ∈ S, c t = 0) : c = 0 := by
  obtain ⟨v, hv⟩ := s.onto _ hc
  rw [s.A_eq_sum] at hv
  have hcv : ∀ t, dot (s.α t) v = c t := by
    have h := Fintype.linearIndependent_iff.mp hind (fun t => dot (s.α t) v - c t) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hv, sub_self])
    intro t; exact sub_eq_zero.mp (h t)
  have hv0 : v = 0 := s.six S hS v fun t ht => by rw [hcv, hz t ht]
  funext t
  rw [← hcv, hv0]
  simp [dot]

/-- Version with at most four nonzero coefficients. -/
theorem coeff_eq_zero_of_alt_four (hind : LinearIndependent F s.dyad) (c : Fin 10 → F)
    (hc : ∑ t, c t • s.dyad t ∈ altSubmodule F) (T : Finset (Fin 10)) (hT : T.card ≤ 4)
    (hz : ∀ t ∉ T, c t = 0) : c = 0 := by
  classical
  have hcard : 6 ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  exact s.coeff_eq_zero_of_alt hind c hc S hSc fun t ht =>
    hz t (Finset.mem_sdiff.mp (hS ht)).2

theorem finrank_dyadSpan_ten (hind : LinearIndependent F s.dyad) : finrank F s.dyadSpan = 10 := by
  exact (finrank_span_eq_card hind).trans (Fintype.card_fin 10)

theorem finrank_polarSpan_le_four [CharP F 2] (hind : LinearIndependent F s.dyad) :
    finrank F s.polarSpan ≤ 4 := by
  have h1 := s.finrank_polarSpan_add
  have h2 := s.finrank_le_polarKer (altSubmodule F) s.alt_le_dyadSpan (fun M hM => polarPart_alt hM)
  rw [finrank_altSubmodule] at h2
  have h3 := s.finrank_dyadSpan_ten hind
  omega

/-- A subspace of the dyad span killed by the polar map and strictly containing the
alternating matrices forces the polar span below four. -/
theorem finrank_polarSpan_le_of_ker [CharP F 2] (hind : LinearIndependent F s.dyad)
    (K : Submodule F (Matrix (Fin 4) (Fin 4) F)) (hK : K ≤ s.dyadSpan)
    (hp : ∀ M ∈ K, polarPart M = 0) : finrank F s.polarSpan + finrank F K ≤ 10 := by
  have h1 := s.finrank_polarSpan_add
  have h2 := s.finrank_le_polarKer K hK hp
  have h3 := s.finrank_dyadSpan_ten hind
  omega

/-- With polar span of dimension four there are no square labels. -/
theorem polarPart_ne_zero_of_four [CharP F 2] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) (h4 : finrank F s.polarSpan = 4) (t : Fin 10) :
    polarPart (s.dyad t) ≠ 0 := by
  intro h0
  have hnot : s.dyad t ∉ altSubmodule F := dyadMatrix_not_alt (hx t) (hy t)
  let K := altSubmodule F ⊔ Submodule.span F {s.dyad t}
  have hKdim : finrank F K = 7 := by
    rw [Submodule.finrank_sup_span_singleton hnot, finrank_altSubmodule]
  have hK : K ≤ s.dyadSpan := sup_le s.alt_le_dyadSpan
    (Submodule.span_le.mpr (by rintro _ rfl; exact Submodule.subset_span ⟨t, rfl⟩))
  have hp : ∀ M ∈ K, polarPart M = 0 := by
    intro M hM
    have : K ≤ LinearMap.ker (polarPart (F := F)) := sup_le (fun N hN => polarPart_alt hN)
      (Submodule.span_le.mpr (by rintro _ rfl; exact h0))
    exact this hM
  have := s.finrank_polarSpan_le_of_ker hind K hK hp
  omega

/-- With polar span of dimension three there is at most one square label. -/
theorem square_unique_of_three [CharP F 2] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) (h3 : finrank F s.polarSpan = 3) {t t' : Fin 10} (ht : polarPart (s.dyad t) = 0)
    (ht' : polarPart (s.dyad t') = 0) : t = t' := by
  classical
  by_contra hne
  by_cases hmem : s.dyad t' ∈ altSubmodule F ⊔ Submodule.span F {s.dyad t}
  · obtain ⟨A, hA, N, hN, hAN⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    let g : Fin 10 → F := fun u => if u = t' then 1 else if u = t then -c else 0
    have hsum : ∑ u, g u • s.dyad u = A := by
      have hg1 : g t' = 1 := by simp [g]
      have hg2 : g t = -c := by simp [g, hne]
      rw [Fintype.sum_eq_add t' t (Ne.symm hne) (fun u hu => by simp [g, hu.1, hu.2]), hg1, hg2,
        one_smul, neg_smul, ← hAN]
      abel
    have hg := s.coeff_eq_zero_of_alt_four hind g (hsum ▸ hA) {t, t'}
      (Finset.card_le_two.trans (by norm_num)) (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [g, hu.1, hu.2])
    have := congrFun hg t'
    simp [g] at this
  · have hnot : s.dyad t ∉ altSubmodule F := dyadMatrix_not_alt (hx t) (hy t)
    let K := (altSubmodule F ⊔ Submodule.span F {s.dyad t}) ⊔ Submodule.span F {s.dyad t'}
    have hKdim : finrank F K = 8 := by
      rw [Submodule.finrank_sup_span_singleton hmem, Submodule.finrank_sup_span_singleton hnot,
        finrank_altSubmodule]
    have hK : K ≤ s.dyadSpan := sup_le (sup_le s.alt_le_dyadSpan
      (Submodule.span_le.mpr (by rintro _ rfl; exact Submodule.subset_span ⟨t, rfl⟩)))
      (Submodule.span_le.mpr (by rintro _ rfl; exact Submodule.subset_span ⟨t', rfl⟩))
    have hp : ∀ M ∈ K, polarPart M = 0 := by
      intro M hM
      have : K ≤ LinearMap.ker (polarPart (F := F)) :=
        sup_le (sup_le (fun N hN => polarPart_alt hN)
          (Submodule.span_le.mpr (by rintro _ rfl; exact ht)))
          (Submodule.span_le.mpr (by rintro _ rfl; exact ht'))
      exact this hM
    have := s.finrank_polarSpan_le_of_ker hind K hK hp
    omega

end RegularSide

end OctonionRank
