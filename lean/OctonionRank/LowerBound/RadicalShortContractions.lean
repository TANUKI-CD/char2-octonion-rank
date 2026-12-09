import OctonionRank.LowerBound.NullSliceKernelPairing
import OctonionRank.LowerBound.ReducibleGroupGale

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem zorn_output_active_kernel_annihilates_slice {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x z : Vec 8 F)
    (hz : z ∈ labelKernel d.c (activeLabels d x)) :
    ∀ t : Vec 8 F, dot z (zorn x t) = 0 := by
  intro t
  change dotLinear z (zorn x t) = 0
  rw [zorn_evaluated_term_sum d,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hi : i ∈ activeLabels d x
  · have he : dotLinear z (d.c i) = 0 := by
      change dot z (d.c i) = 0
      simpa only [dot,mul_comm] using (mem_labelKernel _ _ _).mp hz i hi
    rw [he,smul_zero]
  · have he : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using hi
    rw [he,zero_mul,zero_smul]

theorem zorn_second_active_kernel_in_slice_kernel {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (hy : y ∈ labelKernel d.b (activeLabels d x)) : y ∈ (zornLeft x).ker := by
  change zorn x y = 0
  rw [zorn_evaluated_term_sum d]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ activeLabels d x
  · rw [(mem_labelKernel _ _ _).mp hy i hi,mul_zero,zero_smul]
  · have he : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using hi
    rw [he,zero_mul,zero_smul]

private theorem zorn_contraction_zero_coefficients_on_independent_activity {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (y z : Vec 8 F)
    (S : Finset (Fin r)) (hLI : LinearIndependent F (fun i : S => d.a i.1))
    (hOutside : ∀ i ∉ S, dot (d.b i) y * dot (d.c i) z = 0)
    (h : ∀ w : Vec 8 F, dot z (zorn w y) = 0) :
    ∀ i ∈ S, dot (d.b i) y * dot (d.c i) z = 0 := by
  classical
  have hVec : (∑ i : S, (dot (d.b i.1) y * dot (d.c i.1) z) • d.a i.1) = 0 := by
    funext j
    have he := h (Pi.single j 1)
    change dotLinear z (zorn (Pi.single j 1) y) = 0 at he
    rw [zorn_evaluated_term_sum d,map_sum] at he
    simp only [map_smul] at he
    have he' : (∑ i : Fin r, (dot (d.a i) (Pi.single j 1) * dot (d.b i) y) * dot z (d.c i)) = 0 := he
    have hDot (i : Fin r) : dot (d.a i) (Pi.single j 1) = d.a i j := by
      simp [dot,Pi.single_apply,mul_ite]
    have hComm (i : Fin r) : dot z (d.c i) = dot (d.c i) z := by simp only [dot,mul_comm]
    simp only [hDot,hComm,mul_assoc] at he'
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (f := fun i => d.a i j * (dot (d.b i) y * dot (d.c i) z)) (by
        intro i _ hi
        rw [hOutside i hi,mul_zero])] at he'
    rw [Finset.sum_apply]
    change (∑ i : S, (dot (d.b i.1) y * dot (d.c i.1) z) * d.a i.1 j) = 0
    rw [Finset.sum_coe_sort S (fun i => (dot (d.b i) y * dot (d.c i) z) * d.a i j)]
    rw [← he']
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  exact fun i hi => Fintype.linearIndependent_iff.mp hLI _ hVec ⟨i,hi⟩

theorem zorn_opposing_supports_disjoint_of_zero_contraction {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (y z : Vec 8 F)
    (hLI : LinearIndependent F (fun i : activeVectorLabels d.b y => d.a i.1))
    (h : ∀ w : Vec 8 F, dot z (zorn w y) = 0) :
    Disjoint (activeVectorLabels d.b y) (activeVectorLabels d.c z) := by
  have hZero := zorn_contraction_zero_coefficients_on_independent_activity d y z _ hLI
    (fun i hi => mul_eq_zero_of_left (by simpa only [mem_activeVectorLabels,not_not] using hi) _) h
  apply Finset.disjoint_left.mpr
  intro i hi hz
  exact mul_ne_zero ((mem_activeVectorLabels _ _ _).mp hi) ((mem_activeVectorLabels _ _ _).mp hz) (hZero i hi)

theorem zorn_contraction_zero_coefficients_on_output_activity {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (y z : Vec 8 F)
    (hLI : LinearIndependent F (fun i : activeVectorLabels d.c z => d.a i.1))
    (h : ∀ w : Vec 8 F, dot z (zorn w y) = 0) :
    Disjoint (activeVectorLabels d.b y) (activeVectorLabels d.c z) := by
  have hZero := zorn_contraction_zero_coefficients_on_independent_activity d y z _ hLI
    (fun i hi => mul_eq_zero_of_right _ (by simpa only [mem_activeVectorLabels,not_not] using hi)) h
  apply Finset.disjoint_left.mpr
  intro i hy hi
  exact mul_ne_zero ((mem_activeVectorLabels _ _ _).mp hy) ((mem_activeVectorLabels _ _ _).mp hi) (hZero i hi)

theorem zorn_opposing_null_kernel_input_disjoint_of_dimension_ge_two {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (hx : x ≠ 0) (hNull : zornNorm x = 0)
    (hy : y ∈ labelKernel d.b (activeLabels d x))
    (hLI : LinearIndependent F (fun i : activeVectorLabels d.b y => d.a i.1))
    (hZ : 2 ≤ finrank F (labelKernel d.c (activeLabels d x))) :
    ∃ z ∈ labelKernel d.c (activeLabels d x), z ≠ 0 ∧ zornNorm z = 0 ∧
      Disjoint (activeVectorLabels d.c z) (activeLabels d x ∪ activeVectorLabels d.b y) := by
  classical
  let Z := labelKernel d.c (activeLabels d x)
  have hy' := zorn_second_active_kernel_in_slice_kernel d x y hy
  rw [zornLeft_ker_eq_range_conjugate hx hNull] at hy'
  obtain ⟨t,ht⟩ := hy'
  change zorn (zornConjugate x) t = y at ht
  let φ := (dotLinear t).domRestrict Z
  have hR : finrank F φ.range ≤ 1 := by simpa using (Submodule.finrank_le φ.range)
  have hD := φ.finrank_range_add_finrank_ker
  change finrank F φ.range + finrank F φ.ker = finrank F Z at hD
  change 2 ≤ finrank F Z at hZ
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := φ.ker)).mp
    (show 0 < finrank F φ.ker by omega)
  let z : Vec 8 F := v.1.1
  have hz : z ∈ Z := v.1.2
  have hzN : z ≠ 0 := fun he => hv (Subtype.ext (Subtype.ext he))
  have hzt : dot z t = 0 := by
    have hv0 : dot t z = 0 := v.2
    simpa only [dot,mul_comm] using hv0
  have hFull := zorn_null_kernel_contraction_of_preimage x y z t ht
    (zorn_output_active_kernel_annihilates_slice d x z hz) hzt
  have hSecond := zorn_opposing_supports_disjoint_of_zero_contraction d y z hLI hFull
  refine ⟨z,hz,hzN,active_output_kernel_totallySingular d hx z hz,?_⟩
  apply Finset.disjoint_left.mpr
  intro i hi hu
  rcases Finset.mem_union.mp hu with hx' | hy'
  · exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hz i hx')
  · exact Finset.disjoint_left.mp hSecond hy' hi

end OctonionRank
