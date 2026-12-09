import OctonionRank.LowerBound.FiveCircuitCentralCount

/-! The central forms of a nonsingular five-circuit radical are collinear.

With a nonsingular radical and its null vector `x₀`, all local labels vanishing at `x₀`
(at least four of them, `central_ge_four`) vanish on one totally singular pencil `P ∋ x₀`
inside the annihilator `W`; hence `P` is supported on at most nine labels. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- A null pair `x, p` with `x ⊥ p` that is separated by a third vector spans a totally
singular pencil. -/
theorem span_pair_pencil {W : Submodule F (Vec 8 F)} {x p q : Vec 8 F} (hx : x ≠ 0)
    (hxW : x ∈ W) (hpW : p ∈ W) (hx0 : zornNorm x = 0) (hp0 : zornNorm p = 0)
    (hxp : zornPolar x p = 0) (hxq : zornPolar x q = 0) (hpq : zornPolar p q ≠ 0) :
    finrank F (Submodule.span F ({x, p} : Set (Vec 8 F))) = 2 ∧
      TotallySingular (Submodule.span F ({x, p} : Set (Vec 8 F))) ∧
      Submodule.span F ({x, p} : Set (Vec 8 F)) ≤ W ∧
      x ∈ Submodule.span F ({x, p} : Set (Vec 8 F)) ∧
      ∀ g : Vec 8 F, dot g x = 0 → dot g p = 0 →
        ∀ w ∈ Submodule.span F ({x, p} : Set (Vec 8 F)), dot g w = 0 := by
  refine ⟨?_, ?_, ?_, Submodule.subset_span (by simp), ?_⟩
  · have hInd : LinearIndependent F ![x, p] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e := congrArg (fun t => zornPolar t q) hab
      simp only [zornPolar_add_left, zornPolar_smul_left, hxq, zornPolar_zero_left'] at e
      have hb : b = 0 := by
        have : b * zornPolar p q = 0 := by linear_combination e
        exact (mul_eq_zero.mp this).resolve_right hpq
      subst hb
      rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hx, rfl⟩
    have hr2 : Set.range ![x, p] = ({x, p} : Set (Vec 8 F)) := by
      ext t; simp [eq_comm]; tauto
    rw [← hr2, finrank_span_eq_card hInd, Fintype.card_fin]
  · intro w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [zornNorm_add, zornNorm_smul, zornNorm_smul, zornPolar_smul_left, zornPolar_smul_right,
      hx0, hp0, hxp]
    ring
  · rw [Submodule.span_le]
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hxW
    · exact hpW
  · intro g hgx hgp w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, hgx,
      hgp]
    ring

variable [CharP F 2] [IsAlgClosed F]

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- Two distinct local labels have at most a two-dimensional common kernel in `W`. -/
theorem mem_span_of_two_vanish (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    {s t : Fin 18} (hs : s ∉ E) (ht : t ∉ E) (hst : s ≠ t) {x y w : Vec 8 F}
    (hx : x ∈ labelKernel d.a E) (hy : y ∈ labelKernel d.a E) (hw : w ∈ labelKernel d.a E)
    (hsx : dot (d.a s) x = 0) (hsy : dot (d.a s) y = 0) (hsw : dot (d.a s) w = 0)
    (htx : dot (d.a t) x = 0) (hty : dot (d.a t) y = 0) (htw : dot (d.a t) w = 0)
    (hxy : finrank F (Submodule.span F ({x, y} : Set (Vec 8 F))) = 2) :
    w ∈ Submodule.span F ({x, y} : Set (Vec 8 F)) := by
  classical
  by_contra hn
  set K := Submodule.span F ({x, y} : Set (Vec 8 F))
  set U := Submodule.span F ({x, y, w} : Set (Vec 8 F))
  have hKU : K < U := by
    refine lt_of_le_of_ne (Submodule.span_mono ?_) ?_
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
    · intro h
      apply hn
      change w ∈ K
      rw [h]
      exact Submodule.subset_span (by simp)
  have hU3 : 3 ≤ finrank F U := by
    have := Submodule.finrank_lt_finrank_of_lt hKU
    omega
  have hvan : ∀ i ∈ insert s (insert t E), ∀ z ∈ U, dot (d.a i) z = 0 := by
    intro i hi z hz
    have hval : ∀ z' ∈ ({x, y, w} : Set (Vec 8 F)), dot (d.a i) z' = 0 := by
      intro z' hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases hz' with rfl | rfl | rfl
        · exact hsx
        · exact hsy
        · exact hsw
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases hz' with rfl | rfl | rfl
        · exact htx
        · exact hty
        · exact htw
      · rcases hz' with rfl | rfl | rfl
        · exact (mem_labelKernel _ _ _).mp hx i hi
        · exact (mem_labelKernel _ _ _).mp hy i hi
        · exact (mem_labelKernel _ _ _).mp hw i hi
    have hle : U ≤ LinearMap.ker (dotLinear (d.a i)) := by
      rw [Submodule.span_le]
      exact hval
    exact hle hz
  have hLow := four_circuit_three_space_support_lower h12 d U hU3
  have hSub : subspaceSupport d.a U ⊆ Finset.univ \ insert s (insert t E) := by
    intro i hi
    obtain ⟨z, hz, hne⟩ := (mem_subspaceSupport _ _ _).mp hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hi'
    exact hne (hvan i hi' z hz)
  have hc := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hst, hs]), Finset.card_insert_of_notMem ht,
    fr.card] at hc
  omega

/-- **The hyperplane of a central label.** For a central label `j`, the hyperplane
`W ∩ ker α_j` contains a hyperbolic null pair `p, q` with `x₀ ⊥ p, q`, and every other central
label vanishes at exactly one of `p`, `q`. -/
theorem hyper_pair (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0) {x₀ : Vec 8 F}
    (hx₀R : x₀ ∈ pairOrthogonal (labelKernel d.a E) u v) (hx₀ : x₀ ≠ 0) (hx₀0 : zornNorm x₀ = 0)
    {j : Fin 18} (hjE : j ∉ E) (hjx : dot (d.a j) x₀ = 0) :
    ∃ p q : Vec 8 F, p ∈ labelKernel d.a E ∧ q ∈ labelKernel d.a E ∧
      dot (d.a j) p = 0 ∧ dot (d.a j) q = 0 ∧ zornNorm p = 0 ∧ zornNorm q = 0 ∧
      zornPolar p q = 1 ∧
      (∀ i ∉ E, i ≠ j → dot (d.a i) x₀ = 0 → dot (d.a i) p = 0 → dot (d.a i) q = 0 → False) ∧
      (∀ i ∉ E, i ≠ j → dot (d.a i) x₀ = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0) := by
  classical
  have hxW := fr.radical_le hx₀R
  have hjL : j ∈ Finset.univ \ E := by simpa using hjE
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
  have hL'mem : ∀ i ∉ E, i ≠ j → i ∈ L' := by
    intro i hiE hij
    simp only [L', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨hij, hiE⟩
  exact ⟨p, q, hpW, hqW, (hHW p hpH).2, (hHW q hqH).2, hp0, hq0, hpq,
    fun i hiE hij h0 hp hq => hnotboth i (hL'mem i hiE hij) h0 hp hq,
    fun i hiE hij h0 => hone i (hL'mem i hiE hij) h0⟩

/-- **Collinearity of central forms.** All central labels vanish on one totally singular pencil
through `x₀` inside `W`. -/
theorem central_pencil (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0) {x₀ : Vec 8 F}
    (hx₀R : x₀ ∈ pairOrthogonal (labelKernel d.a E) u v) (hx₀ : x₀ ≠ 0) (hx₀0 : zornNorm x₀ = 0) :
    ∃ P : Submodule F (Vec 8 F), finrank F P = 2 ∧ TotallySingular P ∧
      P ≤ labelKernel d.a E ∧ x₀ ∈ P ∧
      ∀ t ∉ E, dot (d.a t) x₀ = 0 → ∀ w ∈ P, dot (d.a t) w = 0 := by
  classical
  have hxW := fr.radical_le hx₀R
  have h4 := fr.central_ge_four h12 hNS hx₀R hx₀ hx₀0
  set J := (Finset.univ \ E).filter (fun t => dot (d.a t) x₀ = 0) with hJdef
  have hmemJ : ∀ t, t ∈ J ↔ t ∉ E ∧ dot (d.a t) x₀ = 0 := by
    intro t; simp [J]
  -- the key step: a central label off the pencil of a central pair is impossible
  have key : ∀ y : Vec 8 F, y ∈ labelKernel d.a E →
      finrank F (Submodule.span F ({x₀, y} : Set (Vec 8 F))) = 2 →
      ∀ a b c l : Fin 18, a ∈ J → b ∈ J → c ∈ J → l ∈ J →
      a ≠ b → a ≠ c → b ≠ c → l ≠ a → l ≠ b → l ≠ c →
      dot (d.a a) y = 0 → dot (d.a b) y = 0 → dot (d.a c) y = 0 → dot (d.a l) y ≠ 0 → False := by
    intro y hyW hy2 a b c l haJ hbJ hcJ hlJ hab hac hbc hla hlb hlc hay hby hcy hly
    obtain ⟨ha, hax⟩ := (hmemJ a).mp haJ
    obtain ⟨hb, hbx⟩ := (hmemJ b).mp hbJ
    obtain ⟨hc, hcx⟩ := (hmemJ c).mp hcJ
    obtain ⟨hl, hlx⟩ := (hmemJ l).mp hlJ
    obtain ⟨p', q', hp'W, hq'W, hlp', hlq', -, -, hpq', -, hone'⟩ :=
      fr.hyper_pair h12 hNS hx₀R hx₀ hx₀0 hl hlx
    have fin : ∀ s t : Fin 18, s ∉ E → t ∉ E → s ≠ t → dot (d.a s) x₀ = 0 →
        dot (d.a t) x₀ = 0 → dot (d.a s) y = 0 → dot (d.a t) y = 0 →
        ∀ w w' : Vec 8 F, w ∈ labelKernel d.a E → w' ∈ labelKernel d.a E →
        dot (d.a s) w = 0 → dot (d.a t) w = 0 → dot (d.a l) w = 0 → zornPolar w w' ≠ 0 →
        False := by
      intro s t hs ht hst hsx htx hsy hty w w' hwW hw'W hsw htw hlw hww'
      have hmem := fr.mem_span_of_two_vanish h12 hs ht hst hxW hyW hwW hsx hsy hsw htx hty htw
        hy2
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hmem
      have e : c₂ * dot (d.a l) y = 0 := by
        have h' := hlw
        rw [← hc, fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right,
          fiveCircuit_dot_smul_right, hlx] at h'
        linear_combination h'
      have hc2 : c₂ = 0 := (mul_eq_zero.mp e).resolve_right hly
      apply hww'
      rw [← hc, hc2, zero_smul, add_zero, zornPolar_smul_left, fr.rad x₀ hx₀R w' hw'W, mul_zero]
    have hP1 : zornPolar p' q' ≠ 0 := by rw [hpq']; exact one_ne_zero
    have hP2 : zornPolar q' p' ≠ 0 := by rw [zornPolar_symm, hpq']; exact one_ne_zero
    rcases hone' a ha hla.symm hax with ha' | ha' <;>
    rcases hone' b hb hlb.symm hbx with hb' | hb' <;>
    rcases hone' c hc hlc.symm hcx with hc' | hc' <;>
    first
    | exact fin a b ha hb hab hax hbx hay hby p' q' hp'W hq'W ha' hb' hlp' hP1
    | exact fin a c ha hc hac hax hcx hay hcy p' q' hp'W hq'W ha' hc' hlp' hP1
    | exact fin b c hb hc hbc hbx hcx hby hcy p' q' hp'W hq'W hb' hc' hlp' hP1
    | exact fin a b ha hb hab hax hbx hay hby q' p' hq'W hp'W ha' hb' hlq' hP2
    | exact fin a c ha hc hac hax hcx hay hcy q' p' hq'W hp'W ha' hc' hlq' hP2
    | exact fin b c hb hc hbc hbx hcx hby hcy q' p' hq'W hp'W hb' hc' hlq' hP2
  obtain ⟨i, hiJ⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hiE, hix⟩ := (hmemJ i).mp hiJ
  obtain ⟨p, q, hpW, hqW, hip, hiq, hp0, hq0, hpq, hnb, hone⟩ :=
    fr.hyper_pair h12 hNS hx₀R hx₀ hx₀0 hiE hix
  have hxp : zornPolar x₀ p = 0 := fr.rad x₀ hx₀R p hpW
  have hxq : zornPolar x₀ q = 0 := fr.rad x₀ hx₀R q hqW
  have hPp := span_pair_pencil hx₀ hxW hpW hx₀0 hp0 hxp hxq (by rw [hpq]; exact one_ne_zero)
  have hPq := span_pair_pencil hx₀ hxW hqW hx₀0 hq0 hxq hxp
    (by rw [zornPolar_symm, hpq]; exact one_ne_zero)
  have hcl : (∀ t ∈ J, dot (d.a t) p = 0) ∨ (∀ t ∈ J, dot (d.a t) q = 0) := by
    by_contra! hb
    obtain ⟨⟨l, hlJ, hlp⟩, ⟨k, hkJ, hkq⟩⟩ := hb
    have hli : l ≠ i := by rintro rfl; exact hlp hip
    have hki : k ≠ i := by rintro rfl; exact hkq hiq
    obtain ⟨hlE, hlx⟩ := (hmemJ l).mp hlJ
    obtain ⟨hkE, hkx⟩ := (hmemJ k).mp hkJ
    have hlq : dot (d.a l) q = 0 := (hone l hlE hli hlx).resolve_left hlp
    have hkp : dot (d.a k) p = 0 := (hone k hkE hki hkx).resolve_right hkq
    have hkl : k ≠ l := by rintro rfl; exact hkq hlq
    have hcard : 0 < (((J.erase i).erase k).erase l).card := by
      have h1 := Finset.card_erase_of_mem hiJ
      have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hki, hkJ⟩)
      have h3 := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_erase.mpr ⟨hli, hlJ⟩⟩)
      omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_erase] at hm
    obtain ⟨hml, hmk, hmi, hmJ⟩ := hm
    obtain ⟨hmE, hmx⟩ := (hmemJ m).mp hmJ
    rcases hone m hmE hmi hmx with hmp | hmq
    · exact key p hpW hPp.1 i k m l hiJ hkJ hmJ hlJ hki.symm hmi.symm hmk.symm hli hkl.symm
        hml.symm hip hkp hmp hlp
    · exact key q hqW hPq.1 i l m k hiJ hlJ hmJ hkJ hli.symm hmi.symm hml.symm hki hkl
        hmk.symm hiq hlq hmq hkq
  rcases hcl with h | h
  · obtain ⟨h1, h2, h3, h4', h5⟩ := hPp
    exact ⟨_, h1, h2, h3, h4', fun t ht h0 => h5 _ h0 (h t ((hmemJ t).mpr ⟨ht, h0⟩))⟩
  · obtain ⟨h1, h2, h3, h4', h5⟩ := hPq
    exact ⟨_, h1, h2, h3, h4', fun t ht h0 => h5 _ h0 (h t ((hmemJ t).mpr ⟨ht, h0⟩))⟩

/-- **The central pencil is supported on at most nine labels.** -/
theorem central_pencil_support (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0) :
    ∃ P : Submodule F (Vec 8 F), finrank F P = 2 ∧ TotallySingular P ∧
      P ≤ labelKernel d.a E ∧ (subspaceSupport d.a P).card ≤ 9 := by
  classical
  obtain ⟨x₀, hx₀R, hx₀, hx₀0⟩ := fr.null_radical_exists hNS
  obtain ⟨P, h1, h2, h3, hxP, h5⟩ := fr.central_pencil h12 hNS hx₀R hx₀ hx₀0
  refine ⟨P, h1, h2, h3, ?_⟩
  have h4 := fr.central_ge_four h12 hNS hx₀R hx₀ hx₀0
  have hSub : subspaceSupport d.a P ⊆
      (Finset.univ \ E).filter (fun t => ¬ dot (d.a t) x₀ = 0) := by
    intro t ht
    obtain ⟨w, hw, hne⟩ := (mem_subspaceSupport _ _ _).mp ht
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro htE
      exact hne ((mem_labelKernel _ _ _).mp (h3 hw) t htE)
    · intro h0
      have htE : t ∉ E := fun htE => hne ((mem_labelKernel _ _ _).mp (h3 hw) t htE)
      exact hne (h5 t htE h0 w hw)
  have hc := Finset.card_le_card hSub
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ \ E)
    (fun t => dot (d.a t) x₀ = 0)
  rw [fr.local_card] at hsplit
  omega

end FiveFrame

end OctonionRank
