import OctonionRank.LowerBound.FiveCircuitLocal

/-! The frame of a five-label dependence: the annihilator `W` of dimension four with the
thirteen other labels, a hyperbolic null pair `u,v` in `W`, and the two-dimensional polar
radical `R = pairOrthogonal W u v`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- The frame of a five-label dependence `E` in the first mode. -/
structure FiveFrame (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (u v : Vec 8 F) : Prop where
  card : E.card = 5
  dim : finrank F (labelKernel d.a E) = 4
  supp : subspaceSupport d.a (labelKernel d.a E) = Finset.univ \ E
  hu : u ∈ labelKernel d.a E
  hv : v ∈ labelKernel d.a E
  hu0 : zornNorm u = 0
  hv0 : zornNorm v = 0
  huv : zornPolar u v = 1
  rad2 : finrank F (pairOrthogonal (labelKernel d.a E) u v) = 2
  rad : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, ∀ w ∈ labelKernel d.a E,
    zornPolar r w = 0

variable [CharP F 2] [IsAlgClosed F]

/-- Every five-label dependence has a frame. -/
theorem five_frame_exists (h13 : ZornNoThirteenLabelSingularFour F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : E.card = 5) (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) :
    ∃ u v, FiveFrame d E u v := by
  obtain ⟨_, hW4, hSupp⟩ := five_circuit_annihilator_basic d E hE hDep
  obtain ⟨u, hu, v, hv, hu0, hv0, huv, hR2, hRad⟩ := five_circuit_polar_rank_two h13 d E hE hDep
  exact ⟨u, v, hE, hW4, hSupp, hu, hv, hu0, hv0, huv, hR2, hRad⟩

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

theorem vu (fr : FiveFrame d E u v) : zornPolar v u = 1 := by rw [zornPolar_symm]; exact fr.huv

/-- The frame with the null pair exchanged. -/
theorem swap (fr : FiveFrame d E u v) : FiveFrame d E v u := by
  have hEq : pairOrthogonal (labelKernel d.a E) v u = pairOrthogonal (labelKernel d.a E) u v := by
    ext x
    simp only [mem_pairOrthogonal]
    tauto
  exact ⟨fr.card, fr.dim, fr.supp, fr.hv, fr.hu, fr.hv0, fr.hu0, fr.vu, hEq ▸ fr.rad2,
    hEq ▸ fr.rad⟩

theorem local_card (fr : FiveFrame d E u v) : (Finset.univ \ E).card = 13 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    fr.card]

theorem outside (fr : FiveFrame d E u v) :
    ∀ i ∉ Finset.univ \ E, ∀ w ∈ labelKernel d.a E, dot (d.a i) w = 0 := by
  intro i hi w hw
  have hiE : i ∈ E := by simpa using hi
  exact (mem_labelKernel _ _ _).mp hw i hiE

theorem regular_sum (fr : FiveFrame d E u v) : zornNorm (u + v) ≠ 0 := by
  rw [zornNorm_add, fr.hu0, fr.hv0, fr.huv]; simp

theorem local_maps (fr : FiveFrame d E u v) :
    Function.Injective (conicTermInput d (Finset.univ \ E)) ∧
      Function.Surjective (conicTermOutput d (Finset.univ \ E)) :=
  zorn_local_maps_bijective d _ (u + v)
    (fun i hi => fr.outside i hi _ ((labelKernel d.a E).add_mem fr.hu fr.hv)) fr.regular_sum

theorem input_kernel_bot (fr : FiveFrame d E u v) : labelKernel d.b (Finset.univ \ E) = ⊥ := by
  rw [← conicTermInput_ker]
  exact LinearMap.ker_eq_bot.mpr fr.local_maps.1

theorem output_kernel_bot (fr : FiveFrame d E u v) : labelKernel d.c (Finset.univ \ E) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  funext j
  obtain ⟨t, ht⟩ := fr.local_maps.2 (Pi.single j 1)
  have h := congrArg (fun v => dot v z) ht
  simp only [conicTermOutput_apply, fiveCircuit_dot_sum_left] at h
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [(mem_labelKernel _ _ _).mp hz i.1 i.2, mul_zero])] at h
  have hs : dot (Pi.single j 1 : Vec 8 F) z = z j := by
    simp [dot, Pi.single_apply]
  rw [← hs, ← h]
  rfl

theorem radical_le (fr : FiveFrame d E u v) :
    pairOrthogonal (labelKernel d.a E) u v ≤ labelKernel d.a E := fun _ h => h.1

/-- Decomposition of a vector of `W`. -/
theorem decomp (fr : FiveFrame d E u v) {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) :
    pairOrthogonalProjection u v w ∈ pairOrthogonal (labelKernel d.a E) u v ∧
      w = pairOrthogonalProjection u v w + zornPolar v w • u + zornPolar u w • v :=
  pair_decomposition fr.hu fr.hv hw fr.huv

/-- Polar form on `W` in terms of the pair coordinates. -/
theorem polar_eq (fr : FiveFrame d E u v) {w w' : Vec 8 F} (hw : w ∈ labelKernel d.a E)
    (hw' : w' ∈ labelKernel d.a E) :
    zornPolar w w' = zornPolar v w * zornPolar u w' + zornPolar u w * zornPolar v w' := by
  obtain ⟨hr, he⟩ := fr.decomp hw
  conv_lhs => rw [he]
  rw [zornPolar_add_left, zornPolar_add_left, zornPolar_smul_left, zornPolar_smul_left,
    fr.rad _ hr _ hw']
  ring

/-- If the radical is totally singular, the norm on `W` is the product of the coordinates. -/
theorem norm_eq (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) :
    zornNorm w = zornPolar v w * zornPolar u w := by
  obtain ⟨hr, he⟩ := fr.decomp hw
  set r := pairOrthogonalProjection u v w
  conv_lhs => rw [he]
  simp only [zornNorm_add, zornNorm_smul, zornPolar_add_left, zornPolar_add_right,
    zornPolar_smul_left, zornPolar_smul_right, hSing r hr, fr.hu0, fr.hv0, fr.huv,
    fr.rad r hr u fr.hu, fr.rad r hr v fr.hv, zornPolar_self_eq_zero]
  ring

end FiveFrame

end OctonionRank
