import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

variable {F : Type*} [Field F]

theorem zorn_local_nonzero_input_has_activity
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (x : Vec 8 F) (hx : zornNorm x ≠ 0) (hE : ∀ i ∈ E, dot (d.a i) x = 0)
    (y : Vec 8 F) (hy : y ≠ 0) : ∃ i ∉ E, i ∈ activeVectorLabels d.b y := by
  classical
  by_contra! h
  have hZero : conicTermInput d (Finset.univ \ E) y = 0 := by
    funext i
    change dot (d.b i.1) y = 0
    simpa only [mem_activeVectorLabels,not_not] using h i.1 (Finset.mem_sdiff.mp i.2).2
  exact hy ((conic_term_input_injective d E x hx hE) (hZero.trans (map_zero _).symm))

theorem zorn_local_nonzero_output_has_activity
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (x : Vec 8 F) (hx : zornNorm x ≠ 0) (hE : ∀ i ∈ E, dot (d.a i) x = 0)
    (z : Vec 8 F) (hz : z ≠ 0) : ∃ i ∉ E, i ∈ activeVectorLabels d.c z := by
  classical
  by_contra! h
  let L := Finset.univ \ E
  have hZero (a : L → F) : dot z (conicTermOutput d L a) = 0 := by
    change dotLinear z (conicTermOutput d L a) = 0
    rw [conicTermOutput_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    have he : dot (d.c i.1) z = 0 := by
      simpa only [mem_activeVectorLabels,not_not] using h i.1 (Finset.mem_sdiff.mp i.2).2
    have hr : dotLinear z (d.c i.1) = 0 := by
      change dot z (d.c i.1) = 0
      simpa only [dot,mul_comm] using he
    rw [hr,smul_zero]
  apply hz
  funext j
  obtain ⟨a,ha⟩ := conic_term_output_surjective d E x hx hE (Pi.single j 1)
  have he := hZero a
  rw [ha] at he
  simpa [dot,Pi.single_apply,mul_ite] using he

end OctonionRank
