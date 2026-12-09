import OctonionRank.LowerBound.RegularTenFlatPlanes
import OctonionRank.Reductions.Restriction
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Dimension bookkeeping for one side when its ten dyads are dependent: the polar
parts span at most three dimensions, a three-dimensional polar span has no square
labels, and the case in which every label is a square is impossible. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A nonzero vector orthogonal to a proper subspace. -/
theorem exists_dot_orthogonal (H : Submodule F (Vec 4 F)) (hH : finrank F H < 4) :
    ∃ l : Vec 4 F, l ≠ 0 ∧ ∀ h ∈ H, dot l h = 0 := by
  have hlt : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hH
    omega
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨fun i => f (Pi.single i 1), ?_, fun h hh => ?_⟩
  · intro h0
    apply hf
    refine LinearMap.ext fun v => ?_
    rw [linear_apply_eq_dot, h0]
    simp [dot]
  · rw [← linear_apply_eq_dot]
    have : f h ∈ H.map f := Submodule.mem_map_of_mem hh
    rw [hmap] at this
    exact this

/-- Coordinates of an alternating matrix. -/
def altCoordinates : altSubmodule F →ₗ[F] (Fin 6 → F) where
  toFun M := ![M.1 0 1, M.1 0 2, M.1 0 3, M.1 1 2, M.1 1 3, M.1 2 3]
  map_add' M N := by funext i; fin_cases i <;> rfl
  map_smul' c M := by funext i; fin_cases i <;> rfl

theorem finrank_altSubmodule [CharP F 2] : finrank F (altSubmodule F) = 6 := by
  have hInj : Function.Injective (altCoordinates (F := F)) := by
    intro M N h
    apply Subtype.ext
    have e (k : Fin 6) := congrFun h k
    have h01 := e 0; have h02 := e 1; have h03 := e 2
    have h12 := e 3; have h13 := e 4; have h23 := e 5
    simp only [altCoordinates, LinearMap.coe_mk, AddHom.coe_mk] at h01 h02 h03 h12 h13 h23
    have hM := M.2; have hN := N.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, hM.1, hN.1, hM.2 1 0, hN.2 1 0, hM.2 2 0, hN.2 2 0,
        hM.2 3 0, hN.2 3 0, hM.2 2 1, hN.2 2 1, hM.2 3 1, hN.2 3 1, hM.2 3 2, hN.2 3 2]
  have hSurj : Function.Surjective (altCoordinates (F := F)) := by
    intro v
    refine ⟨⟨!![0, v 0, v 1, v 2; v 0, 0, v 3, v 4; v 1, v 3, 0, v 5; v 2, v 4, v 5, 0],
      fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩, ?_⟩
    funext k
    fin_cases k <;> rfl
  have e := LinearEquiv.ofBijective _ ⟨hInj, hSurj⟩
  rw [e.finrank_eq]
  simp

/-- Coordinatewise square root in an algebraically closed field. -/
noncomputable def vecSqrt [IsAlgClosed F] (v : Vec 4 F) : Vec 4 F :=
  fun i => Classical.choose (IsAlgClosed.exists_pow_nat_eq (v i) (by norm_num : 0 < 2))

theorem vecSqrt_sq [IsAlgClosed F] (v : Vec 4 F) (i : Fin 4) : vecSqrt v i ^ 2 = v i :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (v i) (by norm_num : 0 < 2))

theorem vecSqrt_ne_zero [IsAlgClosed F] {v : Vec 4 F} (hv : v ≠ 0) : vecSqrt v ≠ 0 := by
  intro h
  apply hv
  funext i
  rw [← vecSqrt_sq v i, h]
  simp

theorem sum_sq_char_two [CharP F 2] (f : Fin 4 → F) : (∑ i, f i) ^ 2 = ∑ i, f i ^ 2 := by
  simp only [Fin.sum_univ_four]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination (f 0 * f 1 + f 0 * f 2 + f 0 * f 3 + f 1 * f 2 + f 1 * f 3 + f 2 * f 3) * h2

theorem dot_vecSqrt_sq [CharP F 2] [IsAlgClosed F] (v x : Vec 4 F) :
    dot (vecSqrt v) x ^ 2 = ∑ i, v i * x i ^ 2 := by
  rw [dot, sum_sq_char_two]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, vecSqrt_sq]

namespace RegularSide

variable (s : RegularSide F)

/-- The span of the ten dyads. -/
def dyadSpan : Submodule F (Matrix (Fin 4) (Fin 4) F) := Submodule.span F (Set.range s.dyad)

theorem alt_le_dyadSpan : altSubmodule F ≤ s.dyadSpan := by
  intro M hM
  obtain ⟨v, rfl⟩ := s.onto M hM
  have hA : s.A v = ∑ t, dot (s.α t) v • s.dyad t := by
    ext i j
    rw [← s.sum]
    simp [dyad, Matrix.sum_apply, mul_assoc]
  rw [hA]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem finrank_dyadSpan_le_nine (hrel : ¬ LinearIndependent F s.dyad) :
    finrank F s.dyadSpan ≤ 9 := by
  have hle : finrank F s.dyadSpan ≤ 10 := by
    have := finrank_range_le_card (R := F) (b := s.dyad)
    exact this
  have hne : finrank F s.dyadSpan ≠ 10 := by
    intro h
    apply hrel
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact h.symm
  omega

/-- The span of the ten polar parts. -/
def polarSpan : Submodule F (Matrix (Fin 4) (Fin 4) F) :=
  Submodule.span F (Set.range fun t => polarPart (s.dyad t))

theorem polarSpan_eq_map : s.polarSpan = s.dyadSpan.map polarPart := by
  rw [polarSpan, dyadSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- A subspace of the dyad span killed by the polar map injects into the kernel of the
restricted polar map. -/
def subToPolarKer (K : Submodule F (Matrix (Fin 4) (Fin 4) F)) (hK : K ≤ s.dyadSpan)
    (hp : ∀ M ∈ K, polarPart M = 0) :
    K →ₗ[F] LinearMap.ker ((polarPart (F := F)).domRestrict s.dyadSpan) where
  toFun M := ⟨⟨M.1, hK M.2⟩, hp M.1 M.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_le_polarKer (K : Submodule F (Matrix (Fin 4) (Fin 4) F)) (hK : K ≤ s.dyadSpan)
    (hp : ∀ M ∈ K, polarPart M = 0) :
    finrank F K ≤ finrank F (LinearMap.ker ((polarPart (F := F)).domRestrict s.dyadSpan)) :=
  LinearMap.finrank_le_finrank_of_injective (f := s.subToPolarKer K hK hp) (fun M N h => by
    apply Subtype.ext
    exact congrArg (fun z => z.1.1) h)

theorem finrank_polarSpan_add [CharP F 2] :
    finrank F s.polarSpan + finrank F (LinearMap.ker ((polarPart (F := F)).domRestrict s.dyadSpan)) =
      finrank F s.dyadSpan := by
  rw [polarSpan_eq_map, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem finrank_polarSpan_le_three [CharP F 2] (hrel : ¬ LinearIndependent F s.dyad) :
    finrank F s.polarSpan ≤ 3 := by
  have h1 := s.finrank_polarSpan_add
  have h2 := s.finrank_le_polarKer (altSubmodule F) s.alt_le_dyadSpan (fun M hM => polarPart_alt hM)
  rw [finrank_altSubmodule] at h2
  have h3 := s.finrank_dyadSpan_le_nine hrel
  omega

/-- With a three-dimensional polar span no label is a square. -/
theorem polarPart_ne_zero_of_three [CharP F 2] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) (h3 : finrank F s.polarSpan = 3) (t : Fin 10) :
    polarPart (s.dyad t) ≠ 0 := by
  intro h0
  have hnot : s.dyad t ∉ altSubmodule F := dyadMatrix_not_alt (hx t) (hy t)
  let K := altSubmodule F ⊔ Submodule.span F {s.dyad t}
  have hKdim : finrank F K = 7 := by
    rw [Submodule.finrank_sup_span_singleton hnot, finrank_altSubmodule]
  have hK : K ≤ s.dyadSpan := sup_le s.alt_le_dyadSpan
    (Submodule.span_le.mpr (by
      rintro _ rfl
      exact Submodule.subset_span ⟨t, rfl⟩))
  have hp : ∀ M ∈ K, polarPart M = 0 := by
    intro M hM
    have : K ≤ LinearMap.ker (polarPart (F := F)) := sup_le (fun M hM => polarPart_alt hM)
      (Submodule.span_le.mpr (by rintro _ rfl; exact h0))
    exact this hM
  have h1 := s.finrank_polarSpan_add
  have h2 := s.finrank_le_polarKer K hK hp
  have h4 := s.finrank_dyadSpan_le_nine hrel
  omega

/-- Four square labels force every label to be a square. -/
theorem all_square_of_four [CharP F 2] (S : Finset (Fin 10)) (hS : S.card = 4)
    (hz : ∀ t ∈ S, polarPart (s.dyad t) = 0) (t : Fin 10) : polarPart (s.dyad t) = 0 := by
  have h := s.polar_mem_of_four ⊥ S hS (fun u hu => by rw [hz u hu]; exact Submodule.zero_mem _) t
  simpa using h

/-- Not every label can be a square when the dyads are dependent. -/
theorem not_all_square [CharP F 2] [IsAlgClosed F] (hrel : ¬ LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (hsq : ∀ t, polarPart (s.dyad t) = 0) : False := by
  classical
  have hJ : s.dyadSpan ≤ LinearMap.ker polarPart := by
    rw [dyadSpan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact hsq t
  let d : Matrix (Fin 4) (Fin 4) F →ₗ[F] Vec 4 F :=
    { toFun := fun M i => M i i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdim : finrank F (s.dyadSpan.map d) < 4 := by
    have h := LinearMap.finrank_range_add_finrank_ker (d.domRestrict s.dyadSpan)
    rw [LinearMap.range_domRestrict] at h
    have hker : finrank F (altSubmodule F) ≤ finrank F (LinearMap.ker (d.domRestrict s.dyadSpan)) := by
      let e : altSubmodule F →ₗ[F] LinearMap.ker (d.domRestrict s.dyadSpan) :=
        { toFun := fun M => ⟨⟨M.1, s.alt_le_dyadSpan M.2⟩, by
            ext i; exact M.2.1 i⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := e) (fun M N h => by
        apply Subtype.ext
        have := congrArg (fun z => z.1.1) h
        exact this)
    rw [finrank_altSubmodule] at hker
    have h9 := s.finrank_dyadSpan_le_nine hrel
    omega
  obtain ⟨ν, hν, hνz⟩ := exists_dot_orthogonal _ hdim
  let μ := vecSqrt ν
  have hμ : μ ≠ 0 := vecSqrt_ne_zero hν
  have hμx (t : Fin 10) : dot μ (s.x t) = 0 := by
    have hp := hsq t
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx t) hp
    have hc0 : c ≠ 0 := by rintro rfl; exact hy t (by rw [hc]; simp)
    have hmem : d (s.dyad t) ∈ s.dyadSpan.map d :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
    have h0 := hνz _ hmem
    have h1 : dot μ (s.x t) ^ 2 = 0 := by
      rw [dot_vecSqrt_sq]
      have : d (s.dyad t) = c • fun i => s.x t i ^ 2 := by
        funext i
        change s.x t i * s.y t i = _
        rw [hc]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this] at h0
      simp only [dot, Pi.smul_apply, smul_eq_mul] at h0
      have : c * ∑ i, ν i * s.x t i ^ 2 = 0 := by
        rw [Finset.mul_sum]; rw [← h0]; exact Finset.sum_congr rfl fun i _ => by ring
      exact (mul_eq_zero.mp this).resolve_left hc0
    exact pow_eq_zero_iff (by norm_num) |>.mp h1
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra! h0; exact hμ (funext h0)
  have hEx : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i := by decide
  obtain ⟨j, hj⟩ := hEx i
  have hInd : PairIndependent (Pi.single j 1) μ := ⟨j, i, by simp [Pi.single_apply, hj.symm, hi]⟩
  apply s.cross_pair_false hInd
  intro t
  obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx t) (hsq t)
  have : dot μ (s.y t) = c * dot μ (s.x t) := by
    rw [hc]; simp [dot, Finset.mul_sum, mul_left_comm]
  rw [this, hμx t]; ring

end RegularSide

end OctonionRank
