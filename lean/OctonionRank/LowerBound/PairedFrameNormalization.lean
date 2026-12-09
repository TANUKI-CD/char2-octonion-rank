import OctonionRank.LowerBound.NormalizedPairContraction
import OctonionRank.LowerBound.ModeSymmetry

namespace OctonionRank

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem label_span_preserved_by_nonzero_scalings
    (v : ι → V) (s : ι → F) (hs : ∀ i, s i ≠ 0) (D : Finset ι) :
    labelSpan (F := F) (fun i => s i • v i) D = labelSpan (F := F) v D := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  · rintro _ ⟨i,hi,rfl⟩
    have h := Submodule.smul_mem (labelSpan (F := F) (fun j => s j • v j) D) (s i)⁻¹
      (Submodule.subset_span ⟨i,hi,rfl⟩ : s i • v i ∈ labelSpan (F := F) (fun j => s j • v j) D)
    rwa [smul_smul,inv_mul_cancel₀ (hs i),one_smul] at h

theorem label_span_univ_eq_range_span [Fintype ι] (v : ι → V) :
    labelSpan (F := F) v Finset.univ = Submodule.span F (Set.range v) := by
  rw [labelSpan,Finset.coe_univ,Set.image_univ]

theorem normalize_pair_frame_from_roots
    (P : Submodule F (Vec 8 F)) (hP : finrank F P = 2)
    (v : Fin 5 × Fin 2 → Vec 8 F)
    (hFull : finrank F (Submodule.span F (Set.range v)) = 7)
    (hErase : ∀ i, finrank F (labelSpan (F := F) v (Finset.univ.erase i)) = 7)
    (hPairs : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (Finset.univ \ {(i,0),(i,1)})) = 6)
    (hSmall : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 → LinearIndependent F (fun i : S => v i.1))
    (hRoot : ∀ i : Fin 5, ∃ u : P, u ≠ 0 ∧
      ∀ (j : Fin 5) (k : Fin 2), zornPolar (v (j,k)) u.1 = 0 ↔ j = i) :
    ∃ frame : ZornNormalizedPairFrame P, ∃ s : Fin 5 × Fin 2 → F, (∀ i, s i ≠ 0) ∧
      (∀ i : Fin 5, s (i,0) = 1) ∧ ∀ i, frame.columns i = s i • v i := by
  let A (i : Fin 5 × Fin 2) := zornPencilEvaluation P (v i)
  have hA (i : Fin 5 × Fin 2) : A i ≠ 0 := by
    intro hi
    obtain ⟨u,_,hu⟩ := hRoot (i.1+1)
    have he := (hu i.1 i.2).mp (LinearMap.congr_fun hi u)
    omega
  have hRatio (i : Fin 5) : ∃ t : F, t ≠ 0 ∧ A (i,0) = t • A (i,1) := by
    obtain ⟨u,hu,hZero⟩ := hRoot i
    exact linear_forms_proportional_of_common_nonzero_root hP (A (i,0)) (A (i,1))
      (hA _) (hA _) u hu ((hZero i 0).mpr rfl) ((hZero i 1).mpr rfl)
  choose t ht hRatio' using hRatio
  let s (i : Fin 5 × Fin 2) := if i.2 = 0 then (1 : F) else t i.1
  have hs (i : Fin 5 × Fin 2) : s i ≠ 0 := by
    by_cases h : i.2 = 0 <;> simp [s,h,ht]
  let w (i : Fin 5 × Fin 2) := s i • v i
  have hSpan (D : Finset (Fin 5 × Fin 2)) : labelSpan (F := F) w D = labelSpan (F := F) v D :=
    label_span_preserved_by_nonzero_scalings v s hs D
  refine ⟨{
    columns := w
    full := ?_
    eraseOne := fun i => by rw [hSpan,hErase]
    erasePair := fun i => by rw [hSpan,hPairs]
    smallIndependent := ?_
    pairEvaluations := ?_
    nonzero := ?_
    separate := ?_ },s,hs,fun _ => rfl,fun _ => rfl⟩
  · have h := hSpan Finset.univ
    rw [label_span_univ_eq_range_span,label_span_univ_eq_range_span] at h
    rw [h,hFull]
  · intro D hD
    have h := (hSmall D hD).units_smul (fun i : D => Units.mk0 (s i.1) (hs i.1))
    change LinearIndependent F (fun i : D => (s i.1) • v i.1) at h
    exact h
  · intro i
    change zornPencilEvaluation P (s (i,0) • v (i,0)) = zornPencilEvaluation P (s (i,1) • v (i,1))
    simpa [s,map_smul] using hRatio' i
  · intro i
    change zornPencilEvaluation P (s (i,0) • v (i,0)) ≠ 0
    simpa [s] using hA (i,0)
  · intro i j hij r he
    change zornPencilEvaluation P (s (i,0) • v (i,0)) = r • zornPencilEvaluation P (s (j,0) • v (j,0)) at he
    simp [s] at he
    obtain ⟨u,_,hu⟩ := hRoot j
    have h := LinearMap.congr_fun he u
    change zornPolar (v (i,0)) u.1 = r * zornPolar (v (j,0)) u.1 at h
    rw [(hu j 0).mpr rfl,mul_zero] at h
    exact hij ((hu i 0).mp h)

theorem label_span_of_reindexed_columns {κ : Type*}
    (v : ι → V) (e : κ → ι) (S : Finset κ) [DecidableEq ι] :
    labelSpan (F := F) (fun k => v (e k)) S = labelSpan (F := F) v (S.image e) := by
  rw [labelSpan,labelSpan,Finset.coe_image,Set.image_image]

theorem image_complement_under_label_chart {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (D : Finset ι) (e : κ ≃ D) (S : Finset κ) :
    (Finset.univ \ S).image (fun k => (e k).1) = D \ S.image (fun k => (e k).1) := by
  ext j
  constructor
  · rintro hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_sdiff.mpr ⟨(e k).2,?_⟩
    rintro he
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp he
    exact (Finset.mem_sdiff.mp hk).2 ((e.injective (Subtype.ext he)) ▸ hl)
  · intro hj
    obtain ⟨hjD,hjS⟩ := Finset.mem_sdiff.mp hj
    refine Finset.mem_image.mpr ⟨e.symm ⟨j,hjD⟩,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · intro h
      apply hjS
      exact Finset.mem_image.mpr ⟨e.symm ⟨j,hjD⟩,h,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · exact congrArg Subtype.val (e.apply_symm_apply _)

theorem zorn_normalized_pair_expansion
    {r : ℕ} (d : ZornTrilinearDecomposition F r) (D : Finset (Fin r))
    (e : Fin 5 × Fin 2 ≃ D)
    (a b c : Fin 5 × Fin 2 → Vec 8 F) (sa sb sc : Fin 5 × Fin 2 → F)
    (ha : ∀ k, a k = sa k • d.a (e k).1) (hb : ∀ k, b k = sb k • d.b (e k).1)
    (hc : ∀ k, c k = sc k • d.c (e k).1)
    (ha0 : ∀ i : Fin 5, sa (i,0) = 1) (hb0 : ∀ i : Fin 5, sb (i,0) = 1)
    (hc0 : ∀ i : Fin 5, sc (i,0) = 1)
    (haN : ∀ k, sa k ≠ 0) (hbN : ∀ k, sb k ≠ 0) (hcN : ∀ k, sc k ≠ 0)
    (x y z : Vec 8 F)
    (hOutside : ∀ i ∉ D, zornPolar (d.a i) x * zornPolar (d.b i) y * zornPolar (d.c i) z = 0) :
    zornPolar (zorn x y) z = ∑ i : Fin 5,
      (zornPolar (a (i,0)) x * zornPolar (b (i,0)) y * zornPolar (c (i,0)) z +
      (sa (i,1) * sb (i,1) * sc (i,1))⁻¹ *
        (zornPolar (a (i,1)) x * zornPolar (b (i,1)) y * zornPolar (c (i,1)) z)) := by
  classical
  rw [d.law,← Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => hOutside i hi)]
  rw [← Finset.sum_coe_sort D]
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,ha (i,0),hb (i,0),hc (i,0),ha0 i,hb0 i,hc0 i]
  simp only [one_smul]
  rw [ha (i,1),hb (i,1),hc (i,1),zornPolar_smul_left,zornPolar_smul_left,zornPolar_smul_left]
  congr 1
  have h (u v w : F) : (sa (i,1) * u) * (sb (i,1) * v) * (sc (i,1) * w) =
      (sa (i,1) * sb (i,1) * sc (i,1)) * (u * v * w) := by ring
  rw [h,inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero (haN _) (hbN _)) (hcN _))]

end OctonionRank
