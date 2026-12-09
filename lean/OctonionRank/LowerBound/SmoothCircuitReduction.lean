import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_smooth_conic_with_quartic_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hFiveA : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hFiveB : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.b I) = 5)
    (hFiveC : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoB : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7)
    (hNoC : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6 ∧
      (activeVectorLabels d.c x).card ≠ 7)
    (hSmoothB : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.b I →
      ∀ x ∈ labelKernel d.b I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.b I, zornPolar x y ≠ 0)
    (hSmoothC : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.c I →
      ∀ x ∈ labelKernel d.c I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.c I, zornPolar x y ≠ 0)
    (t₀ : Option F) (ht₀ : (conicZeroLabels d E p q z t₀).card = 4) : False := by
  classical
  let L := Finset.univ \ E
  let Z := conicZeroLabels d E p q z
  obtain ⟨R,hBoth,hNonempty⟩ := zorn_conic_local_roots_finite d p q z hp hq hpq hpz hqz hz E hE hEzero
  have htR : t₀ ∈ R := (hNonempty t₀).mpr (Finset.card_pos.mp (by rw [ht₀]; decide))
  have hRanks (t : R) : finrank F (labelSpan (F := F) (conicInputGaleRow d L) (Z t.1)) +
      finrank F (labelSpan (F := F) (conicOutputGaleRow d L) (Z t.1)) = (Z t.1).card :=
    zorn_conic_gale_row_rank_sum d p q z hp hq hpq hpz hqz hz E hE hEzero t.1
  have hQuartic (t : R) (hT : (Z t.1).card = 4) :
      finrank F (labelSpan (F := F) (conicInputGaleRow d L) (Z t.1)) = 2 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d L) (Z t.1)) = 2 :=
    zorn_quartic_conic_gale_row_ranks d p q z hp hq hpq hpz hqz hz E hE hEzero t.1 hT
  have hPair (t : R) (hT : (Z t.1).card = 4) :=
    zorn_quartic_conic_gale_projected_pairs d p q z hp hq hpq hpz hqz hz E hE hEzero t.1 hT
  have hPaired (t : R) (hT : (Z t.1).card = 4) :=
      let x := zornConicParameter p q z t.1
      let S := activeLabels d x
      let h8 : S.card = 8 := by rw [conic_active_count_eq d E p q z hEzero t.1,hE,hT]
      let hx := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 t.1
      let hOpp := zorn_null_eight_label_exact_ranks d x hx.1 hx.2.1 h8
      hPair t hT
        (independent_six_labels_in_singular_kernel_support d.b S ((inputRows_rank d S).symm ▸
          hOpp.1) (active_second_kernel_totallySingular d hx.1) hFiveB hSmoothB)
        (independent_six_labels_in_singular_kernel_support d.c S ((outputColumns_rank d S).symm ▸
          hOpp.2) (active_output_kernel_totallySingular d hx.1) hFiveC hSmoothC)
  let e : R ↪ Option F := ⟨Subtype.val, Subtype.val_injective⟩
  have hDistinct (s t : R) (hst : s ≠ t) (hs : (Z s.1).card = 4) (_ : (Z t.1).card = 4) :
      Z s.1 ≠ Z t.1 :=
    zorn_conic_nonempty_zero_sets_unique d p q z hp hq hpq hpz hqz hz E hE hEzero
      s.1 t.1 (fun h => hst (Subtype.ext h)) (Finset.card_pos.mp (by rw [hs]; decide))
  have hNonzero := zorn_conic_actual_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero
  obtain ⟨hTwo,hThree,hFour⟩ :=
    quartic_root_adjacency_from_gale_rows (F := F) (fun t : R => Z t.1)
      (conicInputGaleRow d L) (conicOutputGaleRow d L) (fun i => (hNonzero i).1)
      (fun i => (hNonzero i).2) hRanks hQuartic
      (fun t ht i j hi hj hij => (hPaired t ht i j hi hj hij).1)
      (fun t ht i j hi hj hij => (hPaired t ht i j hi hj hij).2) hDistinct
  have hDegrees (t : R) := zorn_conic_root_degrees d p q z hp hq hpq hpz hqz hz
    E hE hEzero hNoA t.1 ((hNonempty t.1).mp t.2)
  exact zorn_smooth_conic_root_data_contradiction d p q z hp hq hpq hpz hqz hz E hE hEzero
    e hFiveA hFiveC hNoA hNoB hNoC hBoth hDegrees ⟨⟨t₀,htR⟩,ht₀⟩ hTwo hThree hFour

end OctonionRank
