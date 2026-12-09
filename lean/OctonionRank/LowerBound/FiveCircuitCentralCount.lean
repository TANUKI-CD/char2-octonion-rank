import OctonionRank.LowerBound.FiveCircuitCentral

/-! At most three central labels contradict the cleared radical Schur count. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- Active labels at a radical input: the local labels not vanishing there. -/
theorem active_radical_eq (fr : FiveFrame d E u v) [DecidableEq F] {x : Vec 8 F}
    (hxW : x ∈ labelKernel d.a E) :
    activeLabels d x = (Finset.univ \ E).filter (fun t => dot (d.a t) x ≠ 0) := by
  ext t
  rw [mem_activeLabels, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have : t ∉ E := fun htE => h ((mem_labelKernel _ _ _).mp hxW t htE)
    simpa using this
  · exact fun h => h.2

/-- Sylvester's bound at a null input in terms of the kernels of the active labels. -/
theorem sylvester_kernels (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) :
    16 ≤ 4 + (activeLabels d x).card + finrank F (labelKernel d.b (activeLabels d x)) +
      finrank F (labelKernel d.c (activeLabels d x)) := by
  have h := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hx0, outputColumns_rank, inputRows_rank] at h
  have hb := labelKernel_finrank d.b (activeLabels d x)
  have hc := labelKernel_finrank d.c (activeLabels d x)
  omega

/-- **No central labels** is impossible. -/
theorem no_central_impossible [DecidableEq F] (fr : FiveFrame d E u v) {x₀ : Vec 8 F}
    (hx₀R : x₀ ∈ pairOrthogonal (labelKernel d.a E) u v) (hx₀ : x₀ ≠ 0) (hx₀0 : zornNorm x₀ = 0)
    (hJ : ∀ t ∉ E, dot (d.a t) x₀ ≠ 0) : False := by
  classical
  have hxW := fr.radical_le hx₀R
  have hL : (Finset.univ \ E).card = 8 + 5 := by rw [fr.local_card]
  obtain ⟨k, u', ell, hk, hu, hl, hB, hC⟩ := four_circuit_radical_rank_counts 5 d (Finset.univ \ E)
    hL x₀ u v hx₀ hx₀0 fr.hu0 fr.hv0 fr.huv (fr.rad x₀ hx₀R u fr.hu) (fr.rad x₀ hx₀R v fr.hv)
    (fun i hi => ⟨fr.outside i hi x₀ hxW, fr.outside i hi u fr.hu, fr.outside i hi v fr.hv⟩)
    (fun i hi h0 => absurd h0 (hJ i (by simpa using hi)))
    (fun a b g f => by
      rw [Finset.sum_eq_zero]
      intro i hi
      exact absurd (Finset.mem_filter.mp hi).2 (hJ i.1 (by simpa using (Finset.mem_sdiff.mp i.2).2)))
  have hact : (activeLabels d x₀).card = 13 := by
    rw [fr.active_radical_eq hxW, Finset.filter_true_of_mem (fun t ht => hJ t (by simpa using ht)),
      fr.local_card]
  omega

/-- **Central labels.** With a nonsingular radical and its null vector `x₀`, at least four
local labels vanish at `x₀`. -/
theorem central_ge_four [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0) {x₀ : Vec 8 F}
    (hx₀R : x₀ ∈ pairOrthogonal (labelKernel d.a E) u v) (hx₀ : x₀ ≠ 0) (hx₀0 : zornNorm x₀ = 0) :
    4 ≤ ((Finset.univ \ E).filter (fun t => dot (d.a t) x₀ = 0)).card := by
  classical
  by_contra hlt
  push Not at hlt
  set J := (Finset.univ \ E).filter (fun t => dot (d.a t) x₀ = 0)
  have hxW := fr.radical_le hx₀R
  by_cases hJe : J = ∅
  · apply fr.no_central_impossible hx₀R hx₀ hx₀0
    intro t ht h0
    have : t ∈ J := Finset.mem_filter.mpr ⟨by simpa using ht, h0⟩
    rw [hJe] at this
    exact absurd this (Finset.notMem_empty t)
  obtain ⟨j, hjJ⟩ := Finset.nonempty_iff_ne_empty.mpr hJe
  obtain ⟨hjL, hjx⟩ := Finset.mem_filter.mp hjJ
  have hjE : j ∉ E := by simpa using hjL
  set L' := (Finset.univ \ E).erase j
  set H := labelKernel d.a (insert j E)
  have hHW : ∀ w ∈ H, w ∈ labelKernel d.a E ∧ dot (d.a j) w = 0 := by
    intro w hw
    rw [mem_labelKernel] at hw
    exact ⟨(mem_labelKernel _ _ _).mpr fun i hi => hw i (Finset.mem_insert_of_mem hi),
      hw j (Finset.mem_insert_self _ _)⟩
  have hmemH : ∀ w ∈ labelKernel d.a E, dot (d.a j) w = 0 → w ∈ H := by
    intro w hw hwj
    rw [mem_labelKernel]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hwj
    · exact (mem_labelKernel _ _ _).mp hw i hi
  have hOutH : ∀ i ∉ L', ∀ w ∈ H, dot (d.a i) w = 0 := by
    intro i hi w hw
    have : i ∈ insert j E := by
      by_contra hn
      apply hi
      simp only [L', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, not_or] at hn
      exact ⟨hn.1, hn.2⟩
    exact (mem_labelKernel _ _ _).mp hw i this
  have hL'card : L'.card = 8 + 4 := by
    rw [Finset.card_erase_of_mem hjL, fr.local_card]
  -- a polar pair and a null pair in `H`
  obtain ⟨r, hr, hrne⟩ := fr.label_nonzero_on_radical hNS j hjE
  set r₁ := (dot (d.a j) r)⁻¹ • r
  have hr₁ : r₁ ∈ pairOrthogonal (labelKernel d.a E) u v := Submodule.smul_mem _ _ hr
  have hjr : dot (d.a j) r₁ = 1 := by rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hrne]
  have hr₁W := fr.radical_le hr₁
  set u' := u - dot (d.a j) u • r₁
  set v' := v - dot (d.a j) v • r₁
  have hu'H : u' ∈ H := hmemH _ ((labelKernel d.a E).sub_mem fr.hu
    ((labelKernel d.a E).smul_mem _ hr₁W)) (by
      rw [fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, hjr, mul_one, sub_self])
  have hv'H : v' ∈ H := hmemH _ ((labelKernel d.a E).sub_mem fr.hv
    ((labelKernel d.a E).smul_mem _ hr₁W)) (by
      rw [fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, hjr, mul_one, sub_self])
  have hu'v' : zornPolar u' v' = 1 := by
    simp only [u', v', zornPolar_sub_left, zornPolar_sub_right, zornPolar_smul_left,
      zornPolar_smul_right, fr.huv, fr.rad r₁ hr₁ v fr.hv, fr.rad r₁ hr₁ r₁ hr₁W,
      zornPolar_symm u r₁ ▸ fr.rad r₁ hr₁ u fr.hu]
    ring
  obtain ⟨p, hpH, q, hqH, hp0, hq0, hpq⟩ :=
    four_circuit_exists_null_pair hu'H hv'H (by rw [hu'v']; exact one_ne_zero)
  have hpW := (hHW p hpH).1
  have hqW := (hHW q hqH).1
  have hx₀H : x₀ ∈ H := hmemH x₀ hxW hjx
  have hxp : zornPolar x₀ p = 0 := fr.rad x₀ hx₀R p hpW
  have hxq : zornPolar x₀ q = 0 := fr.rad x₀ hx₀R q hqW
  -- the local kernels
  obtain ⟨y₀, hy₀H, hy₀N⟩ := exists_regular_of_polar_ne_zero hpH hqH
    (by rw [hpq]; exact one_ne_zero)
  obtain ⟨hBL, hCL⟩ := local_kernels_bot_of_regular d L' y₀ (fun i hi => hOutH i hi y₀ hy₀H) hy₀N
  -- the support of `H` needs twelve labels
  have hH3 : 3 ≤ finrank F H := by
    have h1 := labelKernel_finrank d.a (insert j E)
    have h2 := four_circuit_finrank_labelSpan_union_le d.a E {j}
    have hRankE : finrank F (labelSpan (F := F) d.a E) = 4 := by
      have := labelKernel_finrank d.a E; rw [fr.dim] at this; omega
    have hins : insert j E = E ∪ {j} := by ext i; simp [or_comm]
    rw [Finset.card_singleton, hRankE, ← hins] at h2
    change finrank F H + _ = 8 at h1
    omega
  have hHsupp := four_circuit_three_space_support_lower h12 d H hH3
  -- no inactive label vanishes at both `p` and `q`
  have hnotboth : ∀ i ∈ L', dot (d.a i) x₀ = 0 → dot (d.a i) p = 0 → dot (d.a i) q = 0 →
      False := by
    intro i hi h0 hp hq
    have hspan : H ≤ Submodule.span F ({x₀, p, q} : Set (Vec 8 F)) := by
      have hInd : LinearIndependent F ![x₀, p, q] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
        have e1 := congrArg (fun w => zornPolar w q) hc
        have e2 := congrArg (fun w => zornPolar w p) hc
        simp only [zornPolar_add_left, zornPolar_smul_left, hxq, hxp, hpq, zornPolar_self_eq_zero, zornPolar_zero_left'] at e1 e2
        rw [zornPolar_symm q p, hpq] at e2
        have c1 : c 1 = 0 := by simpa using e1
        have c2 : c 2 = 0 := by simpa using e2
        rw [c1, c2, zero_smul, zero_smul, add_zero, add_zero] at hc
        have c0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hx₀
        intro m; fin_cases m <;> simp [c0, c1, c2]
      have hle : Submodule.span F ({x₀, p, q} : Set (Vec 8 F)) ≤ H := by
        rw [Submodule.span_le]
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact hx₀H
        · exact hpH
        · exact hqH
      have hr3 : Set.range ![x₀, p, q] = ({x₀, p, q} : Set (Vec 8 F)) := by
        ext w; simp [Fin.exists_fin_succ, eq_comm]; tauto
      have h3 : finrank F (Submodule.span F ({x₀, p, q} : Set (Vec 8 F))) = 3 := by
        rw [← hr3, finrank_span_eq_card hInd, Fintype.card_fin]
      have hH3' : finrank F H ≤ 3 := by
        have := Submodule.finrank_mono (show H ≤ labelKernel d.a E from fun w hw => (hHW w hw).1)
        by_contra hgt
        have h4 : finrank F H = 4 := by rw [fr.dim] at this; omega
        have hEq : H = labelKernel d.a E := Submodule.eq_of_le_of_finrank_eq
          (fun w hw => (hHW w hw).1) (by rw [h4, fr.dim])
        have hmem : j ∈ subspaceSupport d.a (labelKernel d.a E) := by rw [fr.supp]; exact hjL
        obtain ⟨w, hw, hne⟩ := (mem_subspaceSupport _ _ _).mp hmem
        rw [← hEq] at hw
        exact hne (hHW w hw).2
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [h3]; omega)).symm.le
    have hvan : ∀ w ∈ H, dot (d.a i) w = 0 := by
      intro w hw
      have hle : Submodule.span F ({x₀, p, q} : Set (Vec 8 F)) ≤
          LinearMap.ker (dotLinear (d.a i)) := by
        rw [Submodule.span_le]
        intro w' hw'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact h0
        · exact hp
        · exact hq
      exact hle (hspan hw)
    have hSub : subspaceSupport d.a H ⊆ L'.erase i := by
      intro t ht
      obtain ⟨w, hw, hne⟩ := (mem_subspaceSupport _ _ _).mp ht
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact hne (hvan w hw)
      · by_contra hn; exact hne (hOutH t hn w hw)
    have := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem hi, hL'card] at this
    omega
  -- an inactive label vanishes at `p` or at `q`
  have hone : ∀ i ∈ L', dot (d.a i) x₀ = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0 := by
    intro i hi h0
    by_contra! hb
    obtain ⟨hpi, hqi⟩ := hb
    set w := dot (d.a i) q • p - dot (d.a i) p • q
    have hwH : w ∈ H := H.sub_mem (H.smul_mem _ hpH) (H.smul_mem _ hqH)
    have hwi : dot (d.a i) w = 0 := by
      rw [fiveCircuit_dot_sub_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right]; ring
    have hwN : zornNorm w ≠ 0 := by
      have e : zornNorm w = -zornPolar (dot (d.a i) q • p) (dot (d.a i) p • q) :=
        zornNorm_sub_of_nulls (by rw [zornNorm_smul, hp0, mul_zero])
          (by rw [zornNorm_smul, hq0, mul_zero])
      rw [e, zornPolar_smul_left, zornPolar_smul_right, hpq, mul_one, neg_ne_zero]
      exact mul_ne_zero hqi hpi
    set K := Submodule.span F ({x₀, w} : Set (Vec 8 F))
    have hwp : zornPolar w p = -dot (d.a i) p := by
      rw [zornPolar_sub_left, zornPolar_smul_left, zornPolar_smul_left, zornPolar_self_eq_zero,
        zornPolar_symm q p, hpq]; ring
    have hInd : LinearIndependent F ![x₀, w] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e := congrArg (fun t => zornPolar t p) hab
      simp only [zornPolar_add_left, zornPolar_smul_left, hxp, hwp, zornPolar_zero_left'] at e
      have hb : b = 0 := by
        have : b * dot (d.a i) p = 0 := by linear_combination -e
        exact (mul_eq_zero.mp this).resolve_right hpi
      subst hb
      rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hx₀, rfl⟩
    have hr2 : Set.range ![x₀, w] = ({x₀, w} : Set (Vec 8 F)) := by
      ext t; simp [eq_comm]; tauto
    have hK2 : finrank F K = 2 := by
      show finrank F (Submodule.span F ({x₀, w} : Set (Vec 8 F))) = 2
      rw [← hr2, finrank_span_eq_card hInd, Fintype.card_fin]
    have hKH : K ≤ H := by
      rw [Submodule.span_le]
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact hx₀H
      · exact hwH
    have hKpolar : ∀ a ∈ K, ∀ b ∈ K, zornPolar a b = 0 := by
      intro a ha b hb
      obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp ha
      obtain ⟨b₁, b₂, rfl⟩ := Submodule.mem_span_pair.mp hb
      have hxw : zornPolar x₀ w = 0 := fr.rad x₀ hx₀R w (hHW w hwH).1
      simp only [zornPolar_add_left, zornPolar_add_right, zornPolar_smul_left,
        zornPolar_smul_right, zornPolar_self_eq_zero, hxw, zornPolar_symm w x₀ ▸ hxw]
      ring
    have hLow := four_circuit_polar_zero_nonnull_support_lower d K hK2.ge hKpolar w
      (Submodule.subset_span (by simp)) hwN
    have hSub : subspaceSupport d.a K ⊆ L'.erase i := by
      intro t ht
      obtain ⟨w', hw', hne⟩ := (mem_subspaceSupport _ _ _).mp ht
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        apply hne
        obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hw'
        rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right,
          h0, hwi]; ring
      · by_contra hn; exact hne (hOutH t hn w' (hKH hw'))
    have := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem hi, hL'card] at this
    rw [hK2] at hLow
    omega
  -- residues cancel
  have hsep_p : ∀ s : F, p ≠ s • x₀ := by
    intro s hs
    have := hpq
    rw [hs, zornPolar_smul_left, hxq, mul_zero] at this
    exact zero_ne_one this
  have hsep_q : ∀ s : F, q ≠ s • x₀ := by
    intro s hs
    have := hpq
    rw [hs, zornPolar_smul_right, zornPolar_symm, hxp, mul_zero] at this
    exact zero_ne_one this
  have hOut3 : ∀ i ∉ L', dot (d.a i) x₀ = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 :=
    fun i hi => ⟨hOutH i hi x₀ hx₀H, hOutH i hi p hpH, hOutH i hi q hqH⟩
  have hPair : ∀ a b : F, ∀ (g : (conicTermInput d L').range.dualAnnihilator)
      (f : (conicTermOutput d L').ker),
      ∑ i ∈ Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0),
        (dot (d.a i.1) (a • p + b • q))⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0 := by
    intro a b g f
    have hsplit : Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0) =
        Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0) ∪
        Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) q = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h0
        rcases hone i.1 i.2 h0 with h | h
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h0, h⟩
      · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0))
        (Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) q = 0)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact hnotboth i.1 i.2 h1.1 h1.2 h2.2
    rw [hsplit, Finset.sum_union hdisj]
    have e1 : ∑ i ∈ Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0),
        (dot (d.a i.1) (a • p + b • q))⁻¹ * f.1 i * g.1 (Pi.single i 1) =
        b⁻¹ * ∑ i ∈ Finset.univ.filter
          (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0),
          (dot (d.a i.1) q)⁻¹ * f.1 i * g.1 (Pi.single i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hp' := (Finset.mem_filter.mp hi).2.2
      rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, hp',
        mul_zero, zero_add, mul_inv]
      ring
    have e2 : ∑ i ∈ Finset.univ.filter (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) q = 0),
        (dot (d.a i.1) (a • p + b • q))⁻¹ * f.1 i * g.1 (Pi.single i 1) =
        a⁻¹ * ∑ i ∈ Finset.univ.filter
          (fun i : L' => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) q = 0),
          (dot (d.a i.1) p)⁻¹ * f.1 i * g.1 (Pi.single i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hq' := (Finset.mem_filter.mp hi).2.2
      rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, hq',
        mul_zero, add_zero, mul_inv]
      ring
    rw [e1, e2,
      zorn_class_residue d L' (by rw [hL'card]) hBL hCL x₀ p q hx₀ hsep_p hx₀0 hp0 hxp hOut3
        (fun i hi h0 hp => by
          rcases hone i hi h0 with h | h
          · intro hq; exact hnotboth i hi h0 h hq
          · exact absurd h (fun hq => hnotboth i hi h0 hp hq)) g f,
      zorn_class_residue d L' (by rw [hL'card]) hBL hCL x₀ q p hx₀ hsep_q hx₀0 hq0 hxq
        (fun i hi => ⟨(hOut3 i hi).1, (hOut3 i hi).2.2, (hOut3 i hi).2.1⟩)
        (fun i hi h0 hq hp => hnotboth i hi h0 hp hq) g f]
    ring
  -- the count
  obtain ⟨k, u'', ell, hk, hu, hl, hB, hC⟩ := four_circuit_radical_rank_counts 4 d L' hL'card
    x₀ p q hx₀ hx₀0 hp0 hq0 hpq hxp hxq hOut3
    (fun i hi h0 => by
      by_contra! hb; exact hnotboth i hi h0 hb.1 hb.2) hPair
  have hSyl := sylvester_kernels (d := d) x₀ hx₀ hx₀0
  have hact : (activeLabels d x₀).card + J.card = 13 := by
    rw [fr.active_radical_eq hxW]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ \ E)
      (fun t => dot (d.a t) x₀ = 0)
    rw [fr.local_card] at this
    simp only [ne_eq]
    change J.card + _ = 13 at this
    omega
  have hJpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨j, hjJ⟩
  omega

end FiveFrame

end OctonionRank
