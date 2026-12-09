import OctonionRank.LowerBound.SingularSixCircuitCanonical

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- In canonical coordinates `W = ⟨e₀,e₁,e₂⟩`, a totally singular six-circuit is impossible once
the mixed opposing ranks are excluded. Both opposing ranks are then seven, the two missing inputs
use all six circuit labels, the second and output annihilators of the circuit are totally singular
three-spaces, and the first missing input of the second-mode circuit contradicts the Zorn
coordinate formula. -/
theorem zorn_canonical_singular_six_circuit_false [Infinite F]
    (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
    (hM : ZornNoMixedSingularSixCircuit F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S) (hW : labelKernel d.a S = canonicalSingularThreeSpace) :
    False := by
  classical
  have hWN : TotallySingular (labelKernel d.a S) := hW ▸ canonicalSingularThreeSpace_totallySingular
  obtain ⟨hFA,hFB,hFC⟩ := zorn_five_wise_all_modes h5 d
  have hRanks := zorn_singular_six_circuit_opposing_ranks h12 d S hS hWN
  have hMix := hM d S hS hWN
  have hMix' := zorn_no_mixed_singular_six_circuit_swap hM d S hS hWN
  set L := Finset.univ \ S with hL
  have hCover (t : Fin 18) : t ∈ S ∨ t ∈ L := by
    by_cases h : t ∈ S
    · exact Or.inl h
    · exact Or.inr (by simp [hL,h])
  have hb7 : finrank F (labelSpan (F := F) d.b L) = 7 := by omega
  have hc7 : finrank F (labelSpan (F := F) d.c L) = 7 := by omega
  obtain ⟨y0,hy0K,hy0N,hy0Q,hy0S,hy0C⟩ :=
    zorn_singular_six_circuit_second_missing_input d S hS hFA hFC hb7
  obtain ⟨z0,hz0K,hz0N,hz0Q,hz0S,hz0C⟩ :=
    zorn_singular_six_circuit_output_missing_input d S hS hFA hFB hFC hc7
  have hy0W : ∀ w ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), zorn w y0 = 0 := by
    intro w hw
    rw [← hW] at hw
    exact zorn_eq_zero_of_complementary_kernels d S L hCover hw hy0K
  have hy0P := zorn_canonical_right_annihilator y0 hy0W
  have hz0W : ∀ w ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)), ∀ y,
      dot (zorn w y) z0 = 0 := by
    intro w hw y
    rw [← hW] at hw
    exact zorn_dot_eq_zero_of_covering_kernels d S ∅ L
      (fun t => (hCover t).elim Or.inl (fun h => Or.inr (Or.inr h)))
      ((mem_labelKernel _ _ _).mp hw) (by simp) ((mem_labelKernel _ _ _).mp hz0K)
  have hz0P := zorn_canonical_output_annihilator z0 hz0W
  have hy06 : y0 6 ≠ 0 := by
    intro h
    apply hy0N
    funext i
    by_cases hi : i = 6
    · rw [hi,h]; rfl
    · exact hy0P i hi
  have hz07 : z0 7 ≠ 0 := by
    intro h
    apply hz0N
    funext i
    by_cases hi : i = 7
    · rw [hi,h]; rfl
    · exact hz0P i hi
  have hContr : ∀ x, ∑ t, dot (d.a t) x * dot (d.b t) y0 * dot (d.c t) z0 = 0 := by
    intro x
    rw [← zorn_dot_decomposition d]
    exact zorn_missing_lines_contraction x y0 z0 hy0P hz0P
  have hSix : (activeVectorLabels d.b y0).card = 6 ∧ (activeVectorLabels d.c z0).card = 6 := by
    by_contra hne
    have hShort : (activeVectorLabels d.b y0).card ≤ 4 ∨ (activeVectorLabels d.c z0).card ≤ 4 := by
      omega
    have hDis := zorn_zero_contraction_short_supports_disjoint d hFA y0 z0 hContr hShort
    have hU := Finset.card_union_of_disjoint hDis
    have hSub := Finset.card_le_card (Finset.union_subset hy0S hz0S)
    rw [hU,hS.1] at hSub
    omega
  have hy0Eq : activeVectorLabels d.b y0 = S :=
    Finset.eq_of_subset_of_card_le hy0S (by rw [hSix.1,hS.1])
  have hz0Eq : activeVectorLabels d.c z0 = S :=
    Finset.eq_of_subset_of_card_le hz0S (by rw [hSix.2,hS.1])
  -- the output-mode circuit, from the six-term second input
  let κ := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have heAct : activeLabels e (zornConjugate y0) = S := by
    rw [zorn_swapFirstSecond_active,hy0Eq]
  obtain ⟨_,hFeB,hFeC⟩ := zorn_five_wise_all_modes h5 e
  have hCe := zorn_six_active_null_gives_opposing_singular_circuits e hFeB hFeC (zornConjugate y0)
    (zornConjugate_ne_zero hy0N) ((zornNorm_conjugate y0).trans hy0Q) (by rw [heAct,hS.1])
  simp only [heAct] at hCe
  have hCircC : ZornSixLabelCircuit d.c S ∧ TotallySingular (labelKernel d.c S) :=
    singular_six_circuit_transport e.c d.c κ.symm (eval_zero_iff_symm d.c e.c κ
      (zorn_swap_first_second_eval_c d)) (fun x => zornNorm_conjugate x) S hCe.2
  -- the second-mode circuit, from the six-term output covector
  let f := zornOutputCycleInputEquiv (F := F)
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hDAct : activeLabels D (f z0) = S := by
    rw [← hz0Eq]
    exact (zorn_cycle_output_to_first_supports d 0 0 z0).1
  have hfz0 : f z0 ≠ 0 := fun h => hz0N (f.injective (h.trans f.map_zero.symm))
  obtain ⟨_,hFDB,hFDC⟩ := zorn_five_wise_all_modes h5 D
  have hCD := zorn_six_active_null_gives_opposing_singular_circuits D hFDB hFDC (f z0) hfz0
    ((zorn_output_cycle_input_equiv_norm z0).trans hz0Q) (by rw [hDAct,hS.1])
  simp only [hDAct] at hCD
  have hCircB : ZornSixLabelCircuit d.b S ∧ TotallySingular (labelKernel d.b S) :=
    singular_six_circuit_transport D.c d.b f.symm.symm (eval_zero_iff_symm d.b D.c f.symm
      (zorn_cycle_eval_b d)) (fun x => by rw [LinearEquiv.symm_symm]; exact
        zorn_output_cycle_input_equiv_norm x) S hCD.2
  -- the second-mode circuit has first opposing rank seven
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hGa : G.a = d.b := zorn_cycle_cycle_a d
  have hGcirc : ZornSixLabelCircuit G.a S ∧ TotallySingular (labelKernel G.a S) := by
    rw [hGa]; exact hCircB
  have hGb (T : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) G.b T) = finrank F (labelSpan (F := F) d.c T) :=
    (finrank_labelSpan_of_eval_zero_iff D.a G.b _ (zorn_cycle_eval_a D) T).trans
      (finrank_labelSpan_of_eval_zero_iff d.c D.a _ (zorn_cycle_eval_c d) T)
  have hGc (T : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) G.c T) = finrank F (labelSpan (F := F) d.a T) :=
    (finrank_labelSpan_of_eval_zero_iff D.b G.c _ (zorn_cycle_eval_b D) T).trans
      (finrank_labelSpan_of_eval_zero_iff d.a D.b _ (zorn_cycle_eval_a d) T)
  have hGRanks := zorn_singular_six_circuit_opposing_ranks h12 G S hGcirc.1 hGcirc.2
  have hGMix := hM G S hGcirc.1 hGcirc.2
  rw [hGb,hGc] at hGRanks hGMix
  rw [← hL] at hGRanks hGMix
  have ha7 : finrank F (labelSpan (F := F) d.a L) = 7 := by omega
  -- the first missing input
  have hXdim := labelKernel_finrank d.a L
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := labelKernel d.a L)).mp (by omega)
  have hxN : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  -- second annihilator in coordinates
  have hP0dim := zorn_six_circuit_labelKernel_finrank d.b S hCircB.1
  have hP0pat (p : Vec 8 F) (hp : p ∈ labelKernel d.b S) :
      p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 7 = 0 :=
    zorn_second_kernel_against_last_coordinate p z0 hz0P hz07 (fun x =>
      zorn_dot_eq_zero_of_covering_kernels d ∅ S L
        (fun t => (hCover t).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
        (by simp) ((mem_labelKernel _ _ _).mp hp) ((mem_labelKernel _ _ _).mp hz0K))
  obtain ⟨s0,hs0⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS.1]; decide)
  have hP0zero (p : Vec 8 F) (hp : p ∈ labelKernel d.b S) (h0 : p 0 = 0) (h4 : p 4 = 0)
      (h5' : p 5 = 0) : p = 0 := by
    obtain ⟨h1,h2,h3,h7⟩ := hP0pat p hp
    have h6 : p 6 = 0 := by
      by_contra h6
      have hy0p : y0 = (y0 6 / p 6) • p := by
        funext i
        fin_cases i
        · simp [hy0P 0 (by decide),h0]
        · simp [hy0P 1 (by decide),h1]
        · simp [hy0P 2 (by decide),h2]
        · simp [hy0P 3 (by decide),h3]
        · simp [hy0P 4 (by decide),h4]
        · simp [hy0P 5 (by decide),h5']
        · simp [h6]
        · simp [hy0P 7 (by decide),h7]
      have hmem : y0 ∈ labelKernel d.b S := by
        rw [hy0p]; exact Submodule.smul_mem _ _ hp
      have hs := (mem_labelKernel _ _ _).mp hmem s0 hs0
      rw [← hy0Eq] at hs0
      exact (mem_activeVectorLabels _ _ _).mp hs0 hs
    funext i
    fin_cases i <;> simp [h0,h1,h2,h3,h4,h5',h6,h7]
  let π : labelKernel d.b S →ₗ[F] Vec 3 F :=
    { toFun := fun p => ![p.1 0,p.1 4,p.1 5]
      map_add' := fun p q => by funext i; fin_cases i <;> simp
      map_smul' := fun s p => by funext i; fin_cases i <;> simp }
  have hπi : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro p hp
    have h0 : p.1 0 = 0 := by simpa [π] using congrFun hp 0
    have h4 : p.1 4 = 0 := by simpa [π] using congrFun hp 1
    have h5' : p.1 5 = 0 := by simpa [π] using congrFun hp 2
    exact Subtype.ext (hP0zero p.1 p.2 h0 h4 h5')
  have hπs : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hP0dim]; simp)).mp hπi
  have hSecond : ∀ c t₁ t₂ : F, ∃ t₃ : F, zorn x.1 (![c,0,0,0,t₁,t₂,t₃,0] : Vec 8 F) = 0 := by
    intro c t₁ t₂
    obtain ⟨p,hp⟩ := hπs ![c,t₁,t₂]
    have hc : p.1 0 = c := by simpa [π] using congrFun hp 0
    have ht₁ : p.1 4 = t₁ := by simpa [π] using congrFun hp 1
    have ht₂ : p.1 5 = t₂ := by simpa [π] using congrFun hp 2
    obtain ⟨h1,h2,h3,h7⟩ := hP0pat p.1 p.2
    refine ⟨p.1 6,?_⟩
    have hpv : (![c,0,0,0,t₁,t₂,p.1 6,0] : Vec 8 F) = p.1 := by
      funext i
      fin_cases i <;> simp [hc,ht₁,ht₂,h1,h2,h3,h7]
    rw [hpv]
    exact zorn_eq_zero_of_complementary_kernels d L S (fun t => (hCover t).symm) x.2 p.2
  -- output annihilator in coordinates
  have hZ0dim := zorn_six_circuit_labelKernel_finrank d.c S hCircC.1
  have hZ0pat (ζ : Vec 8 F) (hζ : ζ ∈ labelKernel d.c S) :
      ζ 0 = 0 ∧ ζ 1 = 0 ∧ ζ 2 = 0 ∧ ζ 6 = 0 :=
    zorn_output_kernel_against_sixth_coordinate y0 ζ hy0P hy06 (fun x =>
      zorn_dot_eq_zero_of_covering_kernels d ∅ L S
        (fun t => (hCover t).elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h)))
        (by simp) ((mem_labelKernel _ _ _).mp hy0K) ((mem_labelKernel _ _ _).mp hζ))
  have hZ0zero (ζ : Vec 8 F) (hζ : ζ ∈ labelKernel d.c S) (h3 : ζ 3 = 0) (h4 : ζ 4 = 0)
      (h5' : ζ 5 = 0) : ζ = 0 := by
    obtain ⟨h0,h1,h2,h6⟩ := hZ0pat ζ hζ
    have h7 : ζ 7 = 0 := by
      by_contra h7
      have hz0ζ : z0 = (z0 7 / ζ 7) • ζ := by
        funext i
        fin_cases i
        · simp [hz0P 0 (by decide),h0]
        · simp [hz0P 1 (by decide),h1]
        · simp [hz0P 2 (by decide),h2]
        · simp [hz0P 3 (by decide),h3]
        · simp [hz0P 4 (by decide),h4]
        · simp [hz0P 5 (by decide),h5']
        · simp [hz0P 6 (by decide),h6]
        · simp [h7]
      have hmem : z0 ∈ labelKernel d.c S := by
        rw [hz0ζ]; exact Submodule.smul_mem _ _ hζ
      have hs := (mem_labelKernel _ _ _).mp hmem s0 hs0
      rw [← hz0Eq] at hs0
      exact (mem_activeVectorLabels _ _ _).mp hs0 hs
    funext i
    fin_cases i <;> simp [h0,h1,h2,h3,h4,h5',h6,h7]
  let ρ : labelKernel d.c S →ₗ[F] Vec 3 F :=
    { toFun := fun ζ => ![ζ.1 3,ζ.1 4,ζ.1 5]
      map_add' := fun p q => by funext i; fin_cases i <;> simp
      map_smul' := fun s p => by funext i; fin_cases i <;> simp }
  have hρi : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro ζ hζ
    have h3 : ζ.1 3 = 0 := by simpa [ρ] using congrFun hζ 0
    have h4 : ζ.1 4 = 0 := by simpa [ρ] using congrFun hζ 1
    have h5' : ζ.1 5 = 0 := by simpa [ρ] using congrFun hζ 2
    exact Subtype.ext (hZ0zero ζ.1 ζ.2 h3 h4 h5')
  have hρs : Function.Surjective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hZ0dim]; simp)).mp hρi
  obtain ⟨ζ,hζ⟩ := hρs ![1,0,0]
  have hζ3 : ζ.1 3 = 1 := by simpa [ρ] using congrFun hζ 0
  obtain ⟨_,hζ1,hζ2,_⟩ := hZ0pat ζ.1 ζ.2
  have hThird : ∀ y : Vec 8 F, dot (zorn x.1 y) ζ.1 = 0 := fun y =>
    zorn_dot_eq_zero_of_covering_kernels d L ∅ S
      (fun t => (hCover t).elim (fun h => Or.inr (Or.inr h)) Or.inl)
      ((mem_labelKernel _ _ _).mp x.2) (by simp) ((mem_labelKernel _ _ _).mp ζ.2)
  exact hxN (zorn_singular_three_complementary_kernels_force_zero x.1 hSecond ζ.1 hζ1 hζ2
    (by rw [hζ3]; exact one_ne_zero) hThird)

end OctonionRank
