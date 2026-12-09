import OctonionRank.LowerBound.PairedModeCancellation
import OctonionRank.LowerBound.PairedSliceFactors

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def zornPencilEvaluation (P : Submodule F (Vec 8 F)) : Vec 8 F →ₗ[F] Dual F P where
  toFun x := (zornPolarForm x).domRestrict P
  map_add' x y := LinearMap.ext fun p => by
    change zornPolarForm (x + y) p.1 = zornPolarForm x p.1 + zornPolarForm y p.1
    rw [map_add,LinearMap.add_apply]
  map_smul' t x := LinearMap.ext fun p => by
    change zornPolarForm (t • x) p.1 = t * zornPolarForm x p.1
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]

structure ZornNormalizedPairFrame (P : Submodule F (Vec 8 F)) where
  columns : Fin 5 × Fin 2 → Vec 8 F
  full : finrank F (Submodule.span F (Set.range columns)) = 7
  eraseOne : ∀ i, finrank F (labelSpan (F := F) columns (Finset.univ.erase i)) = 7
  erasePair : ∀ i : Fin 5, finrank F (labelSpan (F := F) columns (Finset.univ \ {(i,0),(i,1)})) = 6
  smallIndependent : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 →
    LinearIndependent F (fun i : S => columns i.1)
  pairEvaluations : ∀ i, zornPencilEvaluation P (columns (i,0)) = zornPencilEvaluation P (columns (i,1))
  nonzero : ∀ i, zornPencilEvaluation P (columns (i,0)) ≠ 0
  separate : ∀ i j, i ≠ j → ∀ t : F,
    zornPencilEvaluation P (columns (i,0)) ≠ t • zornPencilEvaluation P (columns (j,0))

def ZornNormalizedPairFrame.evaluate {P : Submodule F (Vec 8 F)} (a : ZornNormalizedPairFrame P) (i : Fin 5) :
    Dual F P := zornPencilEvaluation P (a.columns (i,0))

theorem zorn_polar_vector_synthesis
    (a : Fin 5 → Vec 8 F) (b : Fin 5 → F) (p : Vec 8 F) (q : F)
    (h : ∀ x, (∑ i, b i * zornPolar (a i) x) = q * zornPolar p x) :
    (∑ i, b i • a i) = q • p := by
  apply sub_eq_zero.mp
  apply zornPolarForm_nondegenerate.1
  intro x
  change zornPolarForm ((∑ i, b i • a i)-q • p) x = 0
  rw [map_sub,map_sum,map_smul,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (h x)

private theorem zorn_pair_sum_cut_dimension_and_evaluation [CharP F 2]
    {P : Submodule F (Vec 8 F)} (a : ZornNormalizedPairFrame P)
    (hRank : finrank F (Submodule.span F (Set.range (fun i : Fin 5 => a.columns (i,0) + a.columns (i,1)))) ≤ 3) :
    let U := Submodule.span F (Set.range (fun i : Fin 5 => a.columns (i,0) + a.columns (i,1)))
    let W := zornPolarComplement U
    finrank F W = 6 ∧ ∀ w ∈ W, ∀ i : Fin 5, zornPolar (a.columns (i,0)) w = zornPolar (a.columns (i,1)) w := by
  dsimp only
  let U := Submodule.span F (Set.range (fun i : Fin 5 => a.columns (i,0) + a.columns (i,1)))
  have hDim := (paired_mode_pair_sums_have_rank_two a.columns (zornPencilEvaluation P)
    a.pairEvaluations a.nonzero a.full a.eraseOne a.erasePair a.smallIndependent hRank).1
  change finrank F U = 2 at hDim
  have h := zorn_polar_complement_dimension U
  refine ⟨by change finrank F (zornPolarComplement U) = 6; omega,?_⟩
  intro w hw i
  have hw0 : zornPolar (a.columns (i,0) + a.columns (i,1)) w = 0 :=
    hw _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [zornPolar_add_left] at hw0
  apply sub_eq_zero.mp
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination hw0 - hTwo * zornPolar (a.columns (i,1)) w

set_option maxHeartbeats 1400000 in
theorem zorn_normalized_pair_contraction_impossible [CharP F 2] [Infinite F]
    (P Y Z : Submodule F (Vec 8 F)) (hP : finrank F P = 2) (hY : finrank F Y = 2)
    (hPN : TotallySingular P) (hYN : TotallySingular Y) (hZN : TotallySingular Z)
    (a : ZornNormalizedPairFrame P) (b : ZornNormalizedPairFrame Y) (c : ZornNormalizedPairFrame Z)
    (s : Fin 5 → F) (x₀ y₀ z₀ : Vec 8 F) (hx₀ : x₀ ≠ 0)
    (hxP : zornPencilEvaluation P x₀ = 0)
    (qA : Y → Z → F) (qB : P → Z → F) (qC : P → Y → F)
    (hA : ∀ (y : Y) (z : Z) x, zornPolar (zorn x y.1) z.1 = qA y z * zornPolar x₀ x)
    (hB : ∀ (x : P) (z : Z) y, zornPolar (zorn x.1 y) z.1 = qB x z * zornPolar y₀ y)
    (hC : ∀ (x : P) (y : Y) z, zornPolar (zorn x.1 y.1) z = qC x y * zornPolar z₀ z)
    (hA0 : ∃ y z, qA y z ≠ 0)
    (hDiag : ∀ i, ∃ y z, b.evaluate i y * c.evaluate i z ≠ 0 ∧ qA y z = 0)
    (hExpand : ∀ (x y z : Vec 8 F), x ∈ P ∨ y ∈ Y ∨ z ∈ Z →
      zornPolar (zorn x y) z = ∑ i : Fin 5,
        (zornPolar (a.columns (i,0)) x * zornPolar (b.columns (i,0)) y * zornPolar (c.columns (i,0)) z +
        s i * (zornPolar (a.columns (i,1)) x * zornPolar (b.columns (i,1)) y * zornPolar (c.columns (i,1)) z))) :
    False := by
  have hAE (i : Fin 5) (x : P) : zornPolar (a.columns (i,0)) x.1 = zornPolar (a.columns (i,1)) x.1 :=
    LinearMap.congr_fun (a.pairEvaluations i) x
  have hBE (i : Fin 5) (y : Y) : zornPolar (b.columns (i,0)) y.1 = zornPolar (b.columns (i,1)) y.1 :=
    LinearMap.congr_fun (b.pairEvaluations i) y
  have hCE (i : Fin 5) (z : Z) : zornPolar (c.columns (i,0)) z.1 = zornPolar (c.columns (i,1)) z.1 :=
    LinearMap.congr_fun (c.pairEvaluations i) z
  have hVA (y : Y) (z : Z) : (∑ i, (b.evaluate i y * c.evaluate i z) •
      (a.columns (i,0) + s i • a.columns (i,1))) = qA y z • x₀ := by
    apply zorn_polar_vector_synthesis
    intro x
    rw [← hA y z x,hExpand x y.1 z.1 (Or.inr (Or.inl y.2))]
    apply Finset.sum_congr rfl
    intro i _
    change (zornPolar (b.columns (i,0)) y.1 * zornPolar (c.columns (i,0)) z.1) * _ = _
    rw [← hBE i y,← hCE i z,zornPolar_add_left,zornPolar_smul_left]
    ring
  have hOne := paired_mode_weights_equal_one a.columns (zornPencilEvaluation P) b.evaluate c.evaluate
    a.pairEvaluations a.nonzero b.nonzero c.nonzero a.separate b.separate c.separate
    a.full a.eraseOne a.erasePair a.smallIndependent s x₀ hx₀ hxP qA hA0 hDiag hVA
  have hVB (x : P) (z : Z) : (∑ i, (a.evaluate i x * c.evaluate i z) •
      (b.columns (i,0) + b.columns (i,1))) = qB x z • y₀ := by
    apply zorn_polar_vector_synthesis
    intro y
    rw [← hB x z y,hExpand x.1 y z.1 (Or.inl x.2)]
    apply Finset.sum_congr rfl
    intro i _
    change (zornPolar (a.columns (i,0)) x.1 * zornPolar (c.columns (i,0)) z.1) * _ = _
    rw [← hAE i x,← hCE i z,hOne i,one_mul,zornPolar_add_left]
    ring
  have hVC (x : P) (y : Y) : (∑ i, (a.evaluate i x * b.evaluate i y) •
      (c.columns (i,0) + c.columns (i,1))) = qC x y • z₀ := by
    apply zorn_polar_vector_synthesis
    intro z
    rw [← hC x y z,hExpand x.1 y.1 z (Or.inl x.2)]
    apply Finset.sum_congr rfl
    intro i _
    change (zornPolar (a.columns (i,0)) x.1 * zornPolar (b.columns (i,0)) y.1) * _ = _
    rw [← hAE i x,← hBE i y,hOne i,one_mul,zornPolar_add_left]
    ring
  have hOnes (i : Fin 5) : a.columns (i,0) + s i • a.columns (i,1) = a.columns (i,0) + a.columns (i,1) := by
    rw [hOne i,one_smul]
  simp only [hOnes] at hVA
  have hLine (v : Vec 8 F) : finrank F (Submodule.span F {v}) ≤ 1 := by
    by_cases h : v = 0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]
      decide
    · rw [finrank_span_singleton h]
  have hIn (t : F) (v : Vec 8 F) : t • v ∈ Submodule.span F {v} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hRA := paired_combinations_rank_le_three_of_contraction (fun i => a.columns (i,0) + a.columns (i,1))
    b.evaluate c.evaluate b.separate c.separate b.nonzero c.nonzero _ (hLine x₀) (fun y z => hVA y z ▸ hIn (qA y z) x₀)
  have hRB := paired_combinations_rank_le_three_of_contraction (fun i => b.columns (i,0) + b.columns (i,1))
    a.evaluate c.evaluate a.separate c.separate a.nonzero c.nonzero _ (hLine y₀) (fun x z => hVB x z ▸ hIn (qB x z) y₀)
  have hRC := paired_combinations_rank_le_three_of_contraction (fun i => c.columns (i,0) + c.columns (i,1))
    a.evaluate b.evaluate a.separate b.separate a.nonzero b.nonzero _ (hLine z₀) (fun x y => hVC x y ▸ hIn (qC x y) z₀)
  obtain ⟨hDimA,hEqA⟩ := zorn_pair_sum_cut_dimension_and_evaluation a hRA
  obtain ⟨hDimB,hEqB⟩ := zorn_pair_sum_cut_dimension_and_evaluation b hRB
  obtain ⟨hDimC,hEqC⟩ := zorn_pair_sum_cut_dimension_and_evaluation c hRC
  have hVan (x y z : Vec 8 F)
      (h : x ∈ P ∨ y ∈ Y ∨ z ∈ Z)
      (ha : ∀ i : Fin 5, zornPolar (a.columns (i,0)) x = zornPolar (a.columns (i,1)) x)
      (hb : ∀ i : Fin 5, zornPolar (b.columns (i,0)) y = zornPolar (b.columns (i,1)) y)
      (hc : ∀ i : Fin 5, zornPolar (c.columns (i,0)) z = zornPolar (c.columns (i,1)) z) :
      zornPolar (zorn x y) z = 0 := by
    rw [hExpand x y z h]
    apply Finset.sum_eq_zero
    intro i _
    rw [hOne i,one_mul,← ha i,← hb i,← hc i,← two_mul]
    rw [show (2 : F) = 0 from CharP.cast_eq_zero F 2,zero_mul]
  have hZero := zorn_paired_pencil_vanishing_forces_zero_contraction P Y Z _ _ _ hP hY hPN hYN hZN
    hDimA hDimB hDimC
    (fun p hp y hy z hz => hVan p y z (Or.inl hp) (fun i => hAE i ⟨p,hp⟩)
      (hEqB y hy) (hEqC z hz))
    (fun x hx y hy z hz => hVan x y z (Or.inr (Or.inl hy)) (hEqA x hx)
      (fun i => hBE i ⟨y,hy⟩) (hEqC z hz))
    (fun x hx y hy z hz => hVan x y z (Or.inr (Or.inr hz)) (hEqA x hx)
      (hEqB y hy) (fun i => hCE i ⟨z,hz⟩))
  obtain ⟨x,hx⟩ := exists_polar_eq_one hx₀
  obtain ⟨y,z,hyz⟩ := hA0
  have h := hZero x y.1 y.2 z.1 z.2
  rw [hA y z x,hx,mul_one] at h
  exact hyz h

end OctonionRank
