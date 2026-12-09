import OctonionRank.LowerBound.SixWiseFlatSmallFlats

/-! Regular four-label deletions with prescribed labels. Two labels of an eligible family can be
completed to four labels whose common first annihilator is a polar-regular four-space, with
one label chosen from any eligible subfamily of first rank at least seven. The eligible family
needs only to separate first inputs. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2]

/-- Completion of a hyperbolic pair of labels and a third label off their span. -/
theorem zorn_regular_quadruple_core (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) d.a I) = 6)
    (E : Finset (Fin 18)) (hE : ∀ x : Vec 8 F, x ≠ 0 → ∃ t ∈ E, dot (d.a t) x ≠ 0)
    (i k j : Fin 18)
    (hik : zornPolar (polarDualCoordinates (d.a i)) (polarDualCoordinates (d.a k)) ≠ 0)
    (hj : ∀ s t : F, polarDualCoordinates (d.a j) ≠
      s • polarDualCoordinates (d.a i) + t • polarDualCoordinates (d.a k)) :
    ∃ l ∈ E, ({i, k, j, l} : Finset (Fin 18)).card = 4 ∧
      finrank F (labelKernel d.a {i, k, j, l}) = 4 ∧
      ZornPolarRegular (labelKernel d.a {i, k, j, l}) := by
  classical
  let n : Fin 18 → Vec 8 F := fun t => polarDualCoordinates (d.a t)
  have hdot (t : Fin 18) (x : Vec 8 F) : dot (d.a t) x = zornPolar (n t) x :=
    dot_polarDualCoordinates _ _
  set c := zornPolar (n i) (n k) with hc
  let u := n i
  let v := c⁻¹ • n k
  have huv : zornPolar u v = 1 := by
    simp only [u, v, zornPolar_smul_right]
    exact inv_mul_cancel₀ hik
  obtain ⟨hH6, hreg6⟩ := zorn_pair_orthogonal_top_regular u v huv
  set H6 := pairOrthogonal ⊤ u v with hH6def
  have hmemH6 (x : Vec 8 F) (hx : x ∈ H6) : zornPolar u x = 0 ∧ zornPolar v x = 0 :=
    ⟨hx.2.1, hx.2.2⟩
  have hπmem (t : Vec 8 F) : pairOrthogonalProjection u v t ∈ H6 :=
    pairOrthogonalProjection_mem Submodule.mem_top Submodule.mem_top Submodule.mem_top
      (zornPolar_alternating u) (zornPolar_alternating v) huv
  let w := pairOrthogonalProjection u v (n j)
  have hw : w ∈ H6 := hπmem _
  have hw0 : w ≠ 0 := by
    intro h0
    apply hj (zornPolar v (n j)) (zornPolar u (n j) * c⁻¹)
    have h' : n j + (-zornPolar v (n j)) • n i + (-zornPolar u (n j)) • (c⁻¹ • n k) = 0 := h0
    rw [mul_smul]
    linear_combination (norm := module) h'
  obtain ⟨l, hlE, hl⟩ := hE w hw0
  rw [hdot] at hl
  let w' := pairOrthogonalProjection u v (n l)
  have hw' : w' ∈ H6 := hπmem _
  have hw'w : zornPolar w' w = zornPolar (n l) w := pairOrthogonalProjection_polar hw
  set c' := zornPolar w w' with hc'
  have hc'0 : c' ≠ 0 := by rw [hc', zornPolar_symm, hw'w]; exact hl
  let w'' := c'⁻¹ • w'
  have hw'' : w'' ∈ H6 := H6.smul_mem _ hw'
  have hww'' : zornPolar w w'' = 1 := by
    simp only [w'', zornPolar_smul_right]
    exact inv_mul_cancel₀ hc'0
  have hregW := pairOrthogonal_regular_of_self hreg6 hw hw'' (zornPolar_alternating w)
    (zornPolar_alternating w'') hww''
  have hdimW := pairOrthogonal_finrank_of_self H6 hw hw'' (zornPolar_alternating w)
    (zornPolar_alternating w'') hww''
  set W := pairOrthogonal H6 w w'' with hWdef
  -- distinctness of the four labels
  have hi_k : i ≠ k := by
    intro h
    apply hik
    rw [hc, h]
    exact zornPolar_alternating _
  have hj_i : j ≠ i := by
    intro h
    apply hj 1 0
    rw [h, one_smul, zero_smul, add_zero]
  have hj_k : j ≠ k := by
    intro h
    apply hj 0 1
    rw [h, one_smul, zero_smul, zero_add]
  have hwi : zornPolar (n i) w = 0 := (hmemH6 w hw).1
  have hwk : zornPolar (n k) w = 0 := by
    have h := (hmemH6 w hw).2
    simp only [v, zornPolar_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hik)
  have hwj : zornPolar (n j) w = 0 := by
    rw [← pairOrthogonalProjection_polar hw]
    exact zornPolar_alternating w
  have hl_i : l ≠ i := by intro h; rw [h] at hl; exact hl hwi
  have hl_k : l ≠ k := by intro h; rw [h] at hl; exact hl hwk
  have hl_j : l ≠ j := by intro h; rw [h] at hl; exact hl hwj
  have hcard : ({i, k, j, l} : Finset (Fin 18)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hl_j.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hj_k.symm, hl_k.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hi_k, hj_i.symm, hl_i.symm⟩
  have hrank : finrank F (labelSpan (F := F) d.a {i, k, j, l}) = 4 := by
    rw [finrank_labelSpan_eq_card d.a hA (by omega), hcard]
  have hker : finrank F (labelKernel d.a {i, k, j, l}) = 4 := by
    have := labelKernel_finrank d.a {i, k, j, l}
    omega
  have hle : W ≤ labelKernel d.a {i, k, j, l} := by
    intro x hx
    obtain ⟨hxH, hwx, hw''x⟩ := hx
    obtain ⟨hux, hvx⟩ := hmemH6 x hxH
    refine (mem_labelKernel _ _ _).mpr fun t ht => ?_
    rw [hdot]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hux
    · simp only [v, zornPolar_smul_left] at hvx
      exact (mul_eq_zero.mp hvx).resolve_left (inv_ne_zero hik)
    · rw [← pairOrthogonalProjection_polar hxH]
      exact hwx
    · rw [← pairOrthogonalProjection_polar hxH]
      change zornPolar (c'⁻¹ • w') x = 0 at hw''x
      rw [zornPolar_smul_left] at hw''x
      exact (mul_eq_zero.mp hw''x).resolve_left (inv_ne_zero hc'0)
  have heq : W = labelKernel d.a {i, k, j, l} :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨l, hlE, hcard, hker, ?_⟩
  rw [← heq]
  exact hregW

/-- A regular four-label deletion inside an eligible family containing two prescribed labels and
one label of a subfamily of first rank at least seven. -/
theorem zorn_regular_deletion (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) d.a I) = 6)
    (E Act : Finset (Fin 18)) (hActE : Act ⊆ E)
    (hE : ∀ x : Vec 8 F, x ≠ 0 → ∃ t ∈ E, dot (d.a t) x ≠ 0)
    (hAct : 7 ≤ finrank F (labelSpan (F := F) d.a Act))
    (i j : Fin 18) (hi : i ∈ E) (hj : j ∈ E) (hij : i ≠ j) :
    ∃ S ⊆ E, i ∈ S ∧ j ∈ S ∧ (S ∩ Act).Nonempty ∧ S.card = 4 ∧
      finrank F (labelKernel d.a S) = 4 ∧ ZornPolarRegular (labelKernel d.a S) := by
  classical
  let n : Fin 18 → Vec 8 F := fun t => polarDualCoordinates (d.a t)
  have hdot (t : Fin 18) (x : Vec 8 F) : dot (d.a t) x = zornPolar (n t) x :=
    dot_polarDualCoordinates _ _
  have hnrank (T : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) n T) = finrank F (labelSpan (F := F) d.a T) :=
    finrank_labelSpan_unchanged_of_injective d.a T polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive)
  -- two prescribed labels are independent
  have hpair : ∀ s : F, n j ≠ s • n i := by
    intro s h
    have h2 : finrank F (labelSpan (F := F) d.a {i, j}) = 2 := by
      rw [finrank_labelSpan_eq_card d.a hA (by rw [Finset.card_pair hij]; omega),
        Finset.card_pair hij]
    rw [← hnrank] at h2
    have hle : labelSpan (F := F) n {i, j} ≤ Submodule.span F {n i} := by
      rw [labelSpan, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact Submodule.subset_span rfl
      · rw [h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 := finrank_span_finset_le_card (R := F) ({n i} : Finset (Vec 8 F))
    rw [Finset.coe_singleton, Finset.card_singleton] at h1
    have := (Submodule.finrank_mono hle).trans h1
    omega
  have hni0 : n i ≠ 0 := by
    intro h
    have h1 : finrank F (labelSpan (F := F) d.a {i}) = 1 := by
      rw [finrank_labelSpan_eq_card d.a hA (by simp)]
      simp
    rw [← hnrank, labelSpan, Finset.coe_singleton, Set.image_singleton] at h1
    change finrank F (Submodule.span F {n i}) = 1 at h1
    rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at h1
    exact zero_ne_one h1
  by_cases hij0 : zornPolar (n i) (n j) = 0
  · -- some label of Act pairs nontrivially with the orthogonal pair
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Act, zornPolar (n i) (n k) ≠ 0 ∨ zornPolar (n j) (n k) ≠ 0 := by
      by_contra! h
      have hle : labelSpan (F := F) n Act ≤ labelKernel d.a {i, j} := by
        rw [labelSpan, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        refine (mem_labelKernel _ _ _).mpr fun s hs => ?_
        rw [hdot]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact (h t ht).1
        · exact (h t ht).2
      have h1 := Submodule.finrank_mono hle
      have h2 := labelKernel_finrank d.a {i, j}
      have h3 : finrank F (labelSpan (F := F) d.a {i, j}) = 2 := by
        rw [finrank_labelSpan_eq_card d.a hA (by rw [Finset.card_pair hij]; omega),
          Finset.card_pair hij]
      rw [hnrank] at h1
      omega
    rcases hk' with hik | hjk
    · obtain ⟨l, hlE, hcard, hker, hreg⟩ := zorn_regular_quadruple_core d hA E hE i k j hik
        (by
          intro s t h
          have h' := congrArg (zornPolar (n i)) h
          rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
            zornPolar_alternating, hij0, mul_zero, zero_add] at h'
          have ht0 : t = 0 := (mul_eq_zero.mp h'.symm).resolve_right hik
          apply hpair s
          change polarDualCoordinates (d.a j) = s • polarDualCoordinates (d.a i)
          rw [h, ht0, zero_smul, add_zero])
      refine ⟨{i, k, j, l}, ?_, by simp, by simp, ⟨k, by simp [hk]⟩, hcard, hker, hreg⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hi
      · exact hActE hk
      · exact hj
      · exact hlE
    · obtain ⟨l, hlE, hcard, hker, hreg⟩ := zorn_regular_quadruple_core d hA E hE j k i hjk
        (by
          intro s t h
          have h' := congrArg (zornPolar (n j)) h
          rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
            zornPolar_alternating, zornPolar_symm, hij0, mul_zero, zero_add] at h'
          have ht0 : t = 0 := (mul_eq_zero.mp h'.symm).resolve_right hjk
          have hs0 : s ≠ 0 := by
            intro hs
            apply hni0
            change polarDualCoordinates (d.a i) = 0
            rw [h, hs, ht0, zero_smul, zero_smul, add_zero]
          apply hpair s⁻¹
          change polarDualCoordinates (d.a j) = s⁻¹ • polarDualCoordinates (d.a i)
          rw [h, ht0, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hs0, one_smul])
      refine ⟨{j, k, i, l}, ?_, by simp, by simp, ⟨k, by simp [hk]⟩, hcard, hker, hreg⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hj
      · exact hActE hk
      · exact hi
      · exact hlE
  · -- a label of Act off the span of the hyperbolic pair
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Act, ∀ s t : F, n k ≠ s • n i + t • n j := by
      by_contra! h
      have hle : labelSpan (F := F) n Act ≤ Submodule.span F {n i, n j} := by
        rw [labelSpan, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨s, s', hs⟩ := h t ht
        rw [hs]
        exact Submodule.mem_span_pair.mpr ⟨s, s', rfl⟩
      have h1 := Submodule.finrank_mono hle
      have h2 : finrank F (Submodule.span F {n i, n j}) ≤ 2 := by
        have := finrank_span_finset_le_card (R := F) ({n i, n j} : Finset (Vec 8 F))
        rw [Finset.coe_insert, Finset.coe_singleton] at this
        exact this.trans Finset.card_le_two
      rw [hnrank] at h1
      omega
    obtain ⟨l, hlE, hcard, hker, hreg⟩ := zorn_regular_quadruple_core d hA E hE i j k hij0 hk'
    refine ⟨{i, j, k, l}, ?_, by simp, by simp, ⟨k, by simp [hk]⟩, hcard, hker, hreg⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hActE hk
    · exact hlE

end SixWiseFlat

end OctonionRank
