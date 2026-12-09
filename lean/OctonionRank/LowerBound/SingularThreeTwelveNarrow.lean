import OctonionRank.LowerBound.SingularThreeTwelveCanonical

/-! An eleven-label canonical totally singular three-space forces the seven other labels to have
second factors of rank at least six. Otherwise their common second-input kernel is a minimum
totally singular three-space whose first radical kills all eleven labels, and the common output
kernel of the seven other labels collapses to zero. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem stt_finrank_labelSpan_le_card {ι : Type*} (v : ι → Vec 8 F) (S : Finset ι) :
    finrank F (labelSpan (F := F) v S) ≤ S.card := by
  classical
  have h := finrank_span_finset_le_card (R := F) (S.image v)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

/-- The projection of a vector to the coordinates `(0,4,5)`. -/
def stt_blockProjection : Vec 8 F →ₗ[F] Vec 3 F :=
  LinearMap.pi (fun k : Fin 3 => LinearMap.proj (![0, 4, 5] k))

theorem stt_blockProjection_apply (y : Vec 8 F) : stt_blockProjection y = ![y 0, y 4, y 5] := by
  funext k
  fin_cases k <;> rfl

/-- If the seven labels outside an eleven-label canonical restriction have second factors of
rank at most five, the decomposition cannot exist. -/
theorem zorn_canonical_eleven_second_extras_rank [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (h11 : (subspaceSupport d.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F))).card = 11)
    (hb : finrank F (labelSpan (F := F) d.b
      (Finset.univ \ subspaceSupport d.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F)))) ≤ 5) :
    False := by
  classical
  set I := subspaceSupport d.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) with hIdef
  set O := Finset.univ \ I with hOdef
  have hOI : ∀ t, t ∉ I → t ∈ O := fun t ht => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
  have hW3 := canonicalSingularThreeSpace_finrank (F := F)
  have hWN := canonicalSingularThreeSpace_totallySingular (F := F)
  have hb0 : ∀ i ∈ I, dot (d.b i) (Pi.single 6 1) = 0 :=
    zorn_eleven_label_second_radical d _ hW3 hWN h11 _ (fun x hx => stt_zorn_canonical_mul_e6 x hx)
  have hc0 : ∀ i ∈ I, d.c i 7 = 0 := by
    intro i hi
    have h := zorn_eleven_label_output_radical d _ hW3 hWN h11 (Pi.single 7 1)
      (fun x hx y => stt_zorn_canonical_seven x y hx) i hi
    rwa [stt_dot_single_left] at h
  -- the common second-input kernel of the seven other labels
  set Y := labelKernel d.b O with hYdef
  have hYP : ∀ y ∈ Y, y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 7 = 0 := by
    intro y hy
    have h7 (x : Vec 8 F) : zorn x y 7 = 0 := by
      have h := stt_zorn_contraction_expand d x y (Pi.single 7 1)
      rw [stt_dot_single_right] at h
      rw [h]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ I
      · rw [stt_dot_single_right, hc0 t ht]; ring
      · rw [(mem_labelKernel _ _ _).mp hy t (hOI t ht)]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [stt_zorn_apply_seven] using h7 (Pi.single 4 1)
    · simpa [stt_zorn_apply_seven] using h7 (Pi.single 5 1)
    · simpa [stt_zorn_apply_seven] using h7 (Pi.single 6 1)
    · simpa [stt_zorn_apply_seven] using h7 (Pi.single 7 1)
  have he6 : (Pi.single 6 1 : Vec 8 F) ∉ Y := by
    intro h
    have h0 := stt_zorn_contraction_expand d (Pi.single 3 1) (Pi.single 6 1) (Pi.single 0 1)
    rw [stt_dot_single_right, stt_zorn_e3_e6] at h0
    have hz : (∑ t, dot (d.a t) (Pi.single 3 1) * dot (d.b t) (Pi.single 6 1) *
        dot (d.c t) (Pi.single 0 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ I
      · rw [hb0 t ht]; ring
      · rw [(mem_labelKernel _ _ _).mp h t (hOI t ht)]; ring
    rw [hz] at h0
    exact one_ne_zero h0
  have hYge : 3 ≤ finrank F Y := by
    have h := labelKernel_finrank d.b O
    change finrank F Y + finrank F (labelSpan (F := F) d.b O) = 8 at h
    omega
  -- the projection to the coordinates (0,4,5) is injective on Y
  let π : Y →ₗ[F] Vec 3 F := stt_blockProjection.comp Y.subtype
  have hπ : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hy' : stt_blockProjection y.1 = 0 := hy
    rw [stt_blockProjection_apply] at hy'
    have h0 : y.1 0 = 0 := by simpa using congrFun hy' 0
    have h4 : y.1 4 = 0 := by simpa using congrFun hy' 1
    have h5 : y.1 5 = 0 := by simpa using congrFun hy' 2
    obtain ⟨h1, h2, h3, h7⟩ := hYP y.1 y.2
    have h6 : y.1 6 = 0 := by
      by_contra hne
      apply he6
      have hsm : (Pi.single 6 1 : Vec 8 F) = (y.1 6)⁻¹ • y.1 := by
        funext j
        fin_cases j <;> simp [h0, h1, h2, h3, h4, h5, h7, hne]
      rw [hsm]
      exact Y.smul_mem _ y.2
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  have hY3 : finrank F Y = 3 := by
    have := LinearMap.finrank_le_finrank_of_injective hπ
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  have hπs : Function.Surjective π := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hπ
    · rw [hY3]; simp
  obtain ⟨u0, hu0⟩ := hπs ![1, 0, 0]
  obtain ⟨u4, hu4⟩ := hπs ![0, 1, 0]
  obtain ⟨u5, hu5⟩ := hπs ![0, 0, 1]
  have hYspan : ∀ y ∈ Y, y 6 = y 0 * u0.1 6 + y 4 * u4.1 6 + y 5 * u5.1 6 := by
    intro y hy
    have hcomb : (⟨y, hy⟩ : Y) = y 0 • u0 + y 4 • u4 + y 5 • u5 := by
      apply hπ
      rw [map_add, map_add, map_smul, map_smul, map_smul, hu0, hu4, hu5]
      change stt_blockProjection y = _
      rw [stt_blockProjection_apply]
      funext k
      fin_cases k <;> simp
    have := congrFun (congrArg Subtype.val hcomb) 6
    simpa using this
  set x0 : Vec 8 F := ![-(u0.1 6), -(u4.1 6), -(u5.1 6), 1, 0, 0, 0, 0] with hx0def
  have hrad : ∀ y ∈ Y, zorn x0 y = 0 := by
    intro y hy
    obtain ⟨h1, h2, h3, h7⟩ := hYP y hy
    apply stt_zorn_block_radical _ _ _ y h1 h2 h3 h7
    rw [hYspan y hy]
    ring
  have hYN : TotallySingular Y := by
    intro y hy
    obtain ⟨h1, h2, h3, h7⟩ := hYP y hy
    simp [zornNorm, h1, h2, h3, h7]
  have hsub : subspaceSupport d.b Y ⊆ I := by
    intro i hi
    by_contra hiI
    obtain ⟨y, hy, hne⟩ := (mem_subspaceSupport _ _ _).mp hi
    exact hne ((mem_labelKernel _ _ _).mp hy i (hOI i hiI))
  have hcard := stt_zorn_singular_three_second_support_lower d Y hY3 hYN
  have hEq : subspaceSupport d.b Y = I :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hY11 : (subspaceSupport d.b Y).card = 11 := by rw [hEq]; exact h11
  have hax : ∀ i ∈ I, dot (d.a i) x0 = 0 := fun i hi =>
    zorn_eleven_label_second_space_first_radical d Y hY3 hYN hY11 x0 hrad i (hEq ▸ hi)
  -- the common output kernel of the seven other labels is zero
  have hOcard : O.card = 7 := by
    rw [hOdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, h11]
  have hZge : 1 ≤ finrank F (labelKernel d.c O) := by
    have := labelKernel_finrank d.c O
    have := stt_finrank_labelSpan_le_card d.c O
    omega
  obtain ⟨ζ, hζne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := labelKernel d.c O)).mp (by omega)
  have hζ := ζ.2
  have hζ0 : ζ.1 ≠ 0 := fun h => hζne (Subtype.ext h)
  have hcO : ∀ t ∈ O, dot (d.c t) ζ.1 = 0 := (mem_labelKernel _ _ _).mp hζ
  have hA (x : Vec 8 F) : dot (zorn x (Pi.single 6 1)) ζ.1 = 0 := by
    rw [stt_zorn_contraction_expand d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ I
    · rw [hb0 t ht]; ring
    · rw [hcO t (hOI t ht)]; ring
  have hB (y : Vec 8 F) : dot (zorn x0 y) ζ.1 = 0 := by
    rw [stt_zorn_contraction_expand d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ I
    · rw [hax t ht]; ring
    · rw [hcO t (hOI t ht)]; ring
  have z0 : ζ.1 0 = 0 := by
    have h := hA (Pi.single 3 1)
    simpa [stt_zorn_right_e6, dot, Fin.sum_univ_succ] using h
  have z1 : ζ.1 1 = 0 := by
    have h := hA (Pi.single 5 1)
    simpa [stt_zorn_right_e6, dot, Fin.sum_univ_succ] using h
  have z2 : ζ.1 2 = 0 := by
    have h := hA (Pi.single 4 1)
    simpa [stt_zorn_right_e6, dot, Fin.sum_univ_succ] using h
  have z6 : ζ.1 6 = 0 := by
    have h := hA (Pi.single 7 1)
    simpa [stt_zorn_right_e6, dot, Fin.sum_univ_succ] using h
  have z3 : ζ.1 3 = 0 := by
    have h := hB (Pi.single 7 1)
    rw [hx0def, stt_zorn_radical_e7, z1, z2] at h
    simpa using h
  have z4 : ζ.1 4 = 0 := by
    have h := hB (Pi.single 2 1)
    rw [hx0def, stt_zorn_radical_e2, z2, z6] at h
    simpa using h
  have z5 : ζ.1 5 = 0 := by
    have h := hB (Pi.single 1 1)
    rw [hx0def, stt_zorn_radical_e1, z1, z6] at h
    simpa using h
  have z7 : ζ.1 7 = 0 := by
    by_contra hne
    have hdc (t : Fin 18) : dot (d.c t) ζ.1 = d.c t 7 * ζ.1 7 := by
      simp [dot, Fin.sum_univ_succ, z0, z1, z2, z3, z4, z5, z6]
    have hc7 : ∀ t, d.c t 7 = 0 := by
      intro t
      by_cases ht : t ∈ I
      · exact hc0 t ht
      · have h := hcO t (hOI t ht)
        rw [hdc] at h
        exact (mul_eq_zero.mp h).resolve_right hne
    have h := stt_zorn_contraction_expand d (Pi.single 7 1) (Pi.single 7 1) (Pi.single 7 1)
    rw [stt_dot_single_right, stt_zorn_e7_e7] at h
    simp only [stt_dot_single_right, hc7, mul_zero, Finset.sum_const_zero] at h
    exact one_ne_zero h
  apply hζ0
  funext j
  fin_cases j <;> simp [z0, z1, z2, z3, z4, z5, z6, z7]

end OctonionRank
