import OctonionRank.LowerBound.SingularThreeTwelveWideSums
import OctonionRank.LowerBound.SingularThreeTwelveArrangement
import OctonionRank.LowerBound.SingularThreeTwelveReduction
import OctonionRank.LowerBound.SeparatedProductEvaluations

/-! The graded pole bound excludes eleven-label totally singular three-spaces. Proportional
local first forms are grouped; the pole groups give lines in the projective plane. At most seven
of these lines pass through a point. The counting gives at least nine pole lines, and the
arrangement bound then contradicts the graded charge bound. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

section Forms

theorem stt_finrank_ker_form {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : V →ₗ[F] F) (hφ : φ ≠ 0) : finrank F (LinearMap.ker φ) + 1 = finrank F V := by
  obtain ⟨v, hv⟩ := nonzero_linear_form_has_nonzero_evaluation φ hφ
  have hSurj : Function.Surjective φ := by
    intro t
    refine ⟨(t * (φ v)⁻¹) • v, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
  have h := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self] at h
  omega

/-- Two linear forms on a three-space have a common nonzero zero. -/
theorem stt_exists_common_zero (f g : Vec 3 F →ₗ[F] F) :
    ∃ x : Vec 3 F, x ≠ 0 ∧ f x = 0 ∧ g x = 0 := by
  let φ := f.prod g
  have h := φ.finrank_range_add_finrank_ker
  have hr : finrank F (LinearMap.range φ) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hk : LinearMap.ker φ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hx' := LinearMap.mem_ker.mp hx
  refine ⟨x, hx0, ?_, ?_⟩
  · have := congrArg Prod.fst hx'; simpa [φ] using this
  · have := congrArg Prod.snd hx'; simpa [φ] using this

/-- Common zeros of two non-proportional forms on a three-space are proportional. -/
theorem stt_common_zeros_proportional (f g : Vec 3 F →ₗ[F] F) (hf : f ≠ 0)
    (hfg : ∀ s : F, g ≠ s • f) {x y : Vec 3 F} (hy : y ≠ 0) (hfx : f x = 0) (hgx : g x = 0)
    (hfy : f y = 0) (hgy : g y = 0) : ∃ c : F, x = c • y := by
  have hK := stt_finrank_ker_form f hf
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hK
  set K := LinearMap.ker f with hKdef
  let g' : K →ₗ[F] F := g.domRestrict K
  have hg' : g' ≠ 0 := by
    obtain ⟨v, hgv, hfv⟩ := nonproportional_linear_forms_have_separating_evaluation g f hf hfg
    intro h
    exact hgv (LinearMap.congr_fun h ⟨v, LinearMap.mem_ker.mpr hfv⟩)
  have hK' := stt_finrank_ker_form g' hg'
  have h1 : finrank F (LinearMap.ker g') = 1 := by omega
  let y' : LinearMap.ker g' := ⟨⟨y, LinearMap.mem_ker.mpr hfy⟩, LinearMap.mem_ker.mpr hgy⟩
  have hy' : y' ≠ 0 := by
    intro h; apply hy
    have := congrArg (fun z : LinearMap.ker g' => ((z : K) : Vec 3 F)) h
    simpa [y'] using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y' hy').mp h1
    ⟨⟨x, LinearMap.mem_ker.mpr hfx⟩, LinearMap.mem_ker.mpr hgx⟩
  refine ⟨c, ?_⟩
  have := congrArg (fun z : LinearMap.ker g' => ((z : K) : Vec 3 F)) hc
  simpa [y'] using this.symm

open Classical in
/-- Scaling a nonzero vector so that its first nonzero coordinate is one. -/
noncomputable def sttNormalize (x : Vec 3 F) : Vec 3 F :=
  if x 0 ≠ 0 then (x 0)⁻¹ • x else if x 1 ≠ 0 then (x 1)⁻¹ • x else (x 2)⁻¹ • x

theorem sttNormalize_smul {s : F} (hs : s ≠ 0) (x : Vec 3 F) :
    sttNormalize (s • x) = sttNormalize x := by
  have key : ∀ t : F, (s * t)⁻¹ * s = t⁻¹ := fun t => by
    rw [mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  unfold sttNormalize
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul, key]
  split_ifs <;> simp_all

theorem sttNormalize_eq (x : Vec 3 F) (hx : x ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ sttNormalize x = c • x := by
  unfold sttNormalize
  split_ifs with h0 h1
  · exact ⟨_, inv_ne_zero h0, rfl⟩
  · exact ⟨_, inv_ne_zero h1, rfl⟩
  · refine ⟨_, inv_ne_zero ?_, rfl⟩
    intro h2; apply hx; funext i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

theorem sttNormalize_ne_zero {x : Vec 3 F} (hx : x ≠ 0) : sttNormalize x ≠ 0 := by
  obtain ⟨c, hc, he⟩ := sttNormalize_eq x hx
  rw [he]; exact smul_ne_zero hc hx

theorem sttNormalize_idem {x : Vec 3 F} (hx : x ≠ 0) :
    sttNormalize (sttNormalize x) = sttNormalize x := by
  obtain ⟨c, hc, he⟩ := sttNormalize_eq x hx
  rw [he, sttNormalize_smul hc]
  exact he

theorem sttNormalize_sep {x y : Vec 3 F} (hx : x ≠ 0) (hy : y ≠ 0) (s : F)
    (h : sttNormalize x = s • sttNormalize y) : sttNormalize x = sttNormalize y := by
  have hs : s ≠ 0 := by
    rintro rfl; rw [zero_smul] at h; exact sttNormalize_ne_zero hx h
  rw [← sttNormalize_idem hx, h, sttNormalize_smul hs, sttNormalize_idem hy]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stt_group_vanish_iff {α : ι → Vec 3 F →ₗ[F] F} (hα : ∀ i, α i ≠ 0)
    {J : Finset ι} (hJ : J ∈ formGroups α) {j : ι} (hj : j ∈ J) (x : Vec 3 F) :
    (∀ i ∈ J, α i x = 0) ↔ α j x = 0 := by
  constructor
  · intro h; exact h j hj
  · intro h i hi
    obtain ⟨s, -, hs⟩ := proportional_of_mem_group hα hJ hj hi
    rw [hs, LinearMap.smul_apply, h, smul_zero]

theorem stt_group_vanish_smul {α : ι → Vec 3 F →ₗ[F] F} {J : Finset ι} {x : Vec 3 F}
    (h : ∀ i ∈ J, α i x = 0) (c : F) : ∀ i ∈ J, α i (c • x) = 0 := by
  intro i hi; rw [map_smul, h i hi, smul_zero]

theorem stt_groups_nonproportional {α : ι → Vec 3 F →ₗ[F] F} (hα : ∀ i, α i ≠ 0)
    {J K : Finset ι} (hJ : J ∈ formGroups α) (hK : K ∈ formGroups α) (hJK : J ≠ K)
    {j k : ι} (hj : j ∈ J) (hk : k ∈ K) : ∀ s : F, α k ≠ s • α j := by
  intro s hs
  have hkJ : k ∈ J := by
    rw [mem_group_iff hα hJ k, ← (mem_group_iff hα hJ j).mp hj]
    exact formGroup_eq_of_mem hα ((mem_formGroup_iff α j k).mpr ⟨s, hs⟩)
  exact Finset.disjoint_left.mp (formGroups_disjoint hα hJ hK hJK) hkJ hk

open Classical in
/-- The groups of a family that vanish at a point. -/
noncomputable def sttVanishingGroups (α : ι → Vec 3 F →ₗ[F] F) (P : Finset (Finset ι))
    (x : Vec 3 F) : Finset (Finset ι) :=
  P.filter (fun J => ∀ i ∈ J, α i x = 0)

theorem mem_sttVanishingGroups (α : ι → Vec 3 F →ₗ[F] F) (P : Finset (Finset ι)) (x : Vec 3 F)
    (J : Finset ι) : J ∈ sttVanishingGroups α P x ↔ J ∈ P ∧ ∀ i ∈ J, α i x = 0 := by
  classical
  unfold sttVanishingGroups
  exact Finset.mem_filter

/-- Pairwise intersections of group lines, normalized, form a point set in which two distinct
points share at most one line and every two lines meet. -/
theorem stt_form_arrangement (α : ι → Vec 3 F →ₗ[F] F) (hα : ∀ i, α i ≠ 0)
    (P : Finset (Finset ι)) (hP : P ⊆ formGroups α) :
    ∃ X : Finset (Vec 3 F), (∀ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ s : F, x ≠ s • y) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        (sttVanishingGroups α P x ∩ sttVanishingGroups α P y).card ≤ 1) ∧
      (∀ J ∈ P, ∀ K ∈ P, J ≠ K →
        ∃ x ∈ X, J ∈ sttVanishingGroups α P x ∧ K ∈ sttVanishingGroups α P x) := by
  classical
  have hex : ∀ JK : Finset ι × Finset ι, JK ∈ P.offDiag →
      ∃ x : Vec 3 F, x ≠ 0 ∧ (∀ i ∈ JK.1, α i x = 0) ∧ (∀ i ∈ JK.2, α i x = 0) := by
    rintro ⟨J, K⟩ hJK
    obtain ⟨hJ, hK, -⟩ := Finset.mem_offDiag.mp hJK
    obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups (hP hJ)
    obtain ⟨k, rfl⟩ := exists_rep_of_mem_formGroups (hP hK)
    obtain ⟨x, hx0, hjx, hkx⟩ := stt_exists_common_zero (α j) (α k)
    exact ⟨x, hx0, (stt_group_vanish_iff hα (hP hJ) (self_mem_formGroup α j) x).mpr hjx,
      (stt_group_vanish_iff hα (hP hK) (self_mem_formGroup α k) x).mpr hkx⟩
  choose! pt hpt0 hptJ hptK using hex
  set X := P.offDiag.image (fun JK => sttNormalize (pt JK)) with hXdef
  have hX0 : ∀ x ∈ X, x ≠ 0 := by
    intro x hx
    obtain ⟨JK, hJK, rfl⟩ := Finset.mem_image.mp hx
    exact sttNormalize_ne_zero (hpt0 JK hJK)
  have hsep : ∀ x ∈ X, ∀ y ∈ X, ∀ s : F, x = s • y → x = y := by
    intro x hx y hy s h
    obtain ⟨JK, hJK, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨JK', hJK', rfl⟩ := Finset.mem_image.mp hy
    exact sttNormalize_sep (hpt0 JK hJK) (hpt0 JK' hJK') s h
  refine ⟨X, hX0, fun x hx y hy hxy s h => hxy (hsep x hx y hy s h), ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hlt
    push Not at hlt
    obtain ⟨J, hJ, K, hK, hJK⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_inter, mem_sttVanishingGroups, mem_sttVanishingGroups] at hJ hK
    obtain ⟨⟨hJP, hJx⟩, ⟨-, hJy⟩⟩ := hJ
    obtain ⟨⟨hKP, hKx⟩, ⟨-, hKy⟩⟩ := hK
    obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups (hP hJP)
    obtain ⟨k, rfl⟩ := exists_rep_of_mem_formGroups (hP hKP)
    have hj := self_mem_formGroup α j
    have hk := self_mem_formGroup α k
    obtain ⟨c, hc⟩ := stt_common_zeros_proportional (α j) (α k) (hα j)
      (stt_groups_nonproportional hα (hP hJP) (hP hKP) hJK hj hk) (hX0 y hy)
      (hJx j hj) (hKx k hk) (hJy j hj) (hKy k hk)
    exact hxy (hsep x hx y hy c hc)
  · intro J hJ K hK hJK
    have hmem : (J, K) ∈ P.offDiag := Finset.mem_offDiag.mpr ⟨hJ, hK, hJK⟩
    obtain ⟨c, hc, he⟩ := sttNormalize_eq _ (hpt0 _ hmem)
    refine ⟨sttNormalize (pt (J, K)), Finset.mem_image.mpr ⟨(J, K), hmem, rfl⟩, ?_, ?_⟩
    · rw [mem_sttVanishingGroups, he]; exact ⟨hJ, stt_group_vanish_smul (hptJ _ hmem) c⟩
    · rw [mem_sttVanishingGroups, he]; exact ⟨hK, stt_group_vanish_smul (hptK _ hmem) c⟩

end Forms

theorem stt_two_mul_choose (a : ℕ) : 2 * (a + 1).choose 2 = (a + 1) * a := by
  induction a with
  | zero => rfl
  | succ n ih =>
    have h := Nat.choose_succ_succ (n + 1) 1
    rw [Nat.choose_one_right] at h
    norm_num at h ⊢
    rw [h]
    nlinarith [ih]

/-- The charge of `m` lines through a point is covered by two orders with `m ≤ a + b + 1`. -/
theorem stt_charge_le_orders (m a b : ℕ) (hab : m ≤ a + b + 1) :
    poleBaseLengthCharge m ≤ (a + 1).choose 2 + (b + 1).choose 2 := by
  have hA : (2 * (a + 1).choose 2 : ℤ) = ((a : ℤ) + 1) * a := by exact_mod_cast stt_two_mul_choose a
  have hB : (2 * (b + 1).choose 2 : ℤ) = ((b : ℤ) + 1) * b := by exact_mod_cast stt_two_mul_choose b
  have hm : (m : ℤ) ≤ a + b + 1 := by exact_mod_cast hab
  have hmm : (m : ℤ) * m ≤ ((a : ℤ) + b + 1) * ((a : ℤ) + b + 1) :=
    mul_self_le_mul_self (by positivity) hm
  have hz : (m : ℤ) * m < 4 * (((a + 1).choose 2 : ℕ) + ((b + 1).choose 2 : ℕ) + 1 : ℤ) := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hn : m * m < 4 * ((a + 1).choose 2 + (b + 1).choose 2 + 1) := by exact_mod_cast hz
  unfold poleBaseLengthCharge
  have := Nat.div_lt_of_lt_mul hn
  omega

section Canonical

variable [CharP F 2] [IsAlgClosed F]

/-- At most seven groups of local labels vanish at a nonzero point. -/
theorem stt_vanishing_groups_le_seven (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (h11 : (canonicalLocal d).card = 11) (P : Finset (Finset (canonicalLocal d)))
    (hP : P ⊆ formGroups (localForm d)) {x : Vec 3 F} (hx : x ≠ 0) :
    (sttVanishingGroups (localForm d) P x).card ≤ 7 := by
  classical
  have hα := localForm_ne_zero d
  set T := sttVanishingGroups (localForm d) P x
  have hsub : T.biUnion id ⊆ Finset.univ.filter (fun i => localForm d i x = 0) := by
    intro i hi
    obtain ⟨J, hJ, hiJ⟩ := Finset.mem_biUnion.mp hi
    rw [mem_sttVanishingGroups] at hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ.2 i hiJ⟩
  have hcard : (T.biUnion id).card = ∑ J ∈ T, J.card := by
    apply Finset.card_biUnion
    intro J hJ K hK hJK
    exact formGroups_disjoint hα (hP ((mem_sttVanishingGroups _ _ _ _).mp hJ).1)
      (hP ((mem_sttVanishingGroups _ _ _ _).mp hK).1) hJK
  have hle : T.card ≤ ∑ J ∈ T, J.card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro J hJ
    obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups (hP ((mem_sttVanishingGroups _ _ _ _).mp hJ).1)
    exact Finset.card_pos.mpr ⟨j, self_mem_formGroup _ j⟩
  have h8 : (Finset.univ.filter (fun i : canonicalLocal d => localForm d i x = 0)).card ≤ 7 := by
    convert stt_vanishing_le_seven d h11 hx
  have := Finset.card_le_card hsub
  omega

/-- The graded pole bound excludes canonical eleven-label restrictions. -/
theorem stt_canonical_eleven_false (hG : ZornGradedPoleBound F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (h11 : (canonicalLocal d).card = 11) :
    False := by
  classical
  have hα := localForm_ne_zero d
  have hb7 : finrank F (LinearMap.range (localSecond d)) = 7 := by
    have h1 := labelKernel_finrank d.b (canonicalLocal d)
    rw [stt_finrank_localKernel_b d h11] at h1
    rw [finrank_range_localSecond]; omega
  have hc7 : finrank F (LinearMap.range (localOutput d)) = 7 := by
    have h1 := labelKernel_finrank d.c (canonicalLocal d)
    rw [stt_finrank_localKernel_c d h11] at h1
    rw [finrank_range_localOutput]; omega
  have hcard : Fintype.card (canonicalLocal d) = 11 := by simp [h11]
  obtain ⟨-, -, hX⟩ := hG (localForm d) hα (localSecond d) (localOutput d) (local_factorization d)
    hb7 (by omega) (by rw [hb7, hc7, hcard])
  have haB1 := stt_sum_lossB_le_one d h11
  have haC1 := stt_sum_lossC_le_one d h11
  simp only [hb7, hc7] at hX
  let P := (formGroups (localForm d)).filter
    (fun J => IsPoleGroup (localSecond d) (localOutput d) J)
  have hP : P ⊆ formGroups (localForm d) := Finset.filter_subset _ _
  -- at least eleven minus the losses pole lines
  have hsum := sum_card_formGroups hα
  rw [hcard] at hsum
  have key : ∀ J ∈ formGroups (localForm d), J.card ≤
      galeLossB (localSecond d) J + galeLossC (localOutput d) J + (if J ∈ P then 1 else 0) := by
    intro J hJ
    have hs := stt_group_sylvester d h11 hJ
    by_cases hJP : J ∈ P
    · simp only [hJP, ↓reduceIte]; omega
    · simp only [hJP, ↓reduceIte]
      have : ¬ IsPoleGroup (localSecond d) (localOutput d) J :=
        fun h => hJP (Finset.mem_filter.mpr ⟨hJ, h⟩)
      unfold IsPoleGroup at this; omega
  have hp1 := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hP, hsum] at hp1
  have hp2 : P.card ≤ 11 := by
    rw [← hsum]
    calc P.card ≤ (formGroups (localForm d)).card := Finset.card_le_card hP
      _ = ∑ J ∈ formGroups (localForm d), 1 := Finset.card_eq_sum_ones _
      _ ≤ _ := Finset.sum_le_sum (fun J hJ => by
          obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups hJ
          exact Finset.card_pos.mpr ⟨j, self_mem_formGroup _ j⟩)
  -- the arrangement of pole lines
  obtain ⟨X, hX0, hXsep, hU, hM⟩ := stt_form_arrangement (localForm d) hα P hP
  obtain ⟨sB, sC, hcount, hBsum, hCsum⟩ := hX X hX0 hXsep
  have hpc : ∀ x, poleCountAt (localForm d) (localSecond d) (localOutput d) x =
      (sttVanishingGroups (localForm d) P x).card := by
    intro x
    unfold poleCountAt sttVanishingGroups
    rw [Finset.filter_filter]
  have hch : ∑ x ∈ X, poleBaseLengthCharge (sttVanishingGroups (localForm d) P x).card ≤
      ∑ x ∈ X, (sB x + 1).choose 2 + ∑ x ∈ X, (sC x + 1).choose 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x hx => stt_charge_le_orders _ _ _ (by
      rw [← hpc]; exact hcount x hx))
  have hSub : ∀ x ∈ X, sttVanishingGroups (localForm d) P x ⊆ P :=
    fun x _ => Finset.filter_subset _ _
  have h7 : ∀ x ∈ X, (sttVanishingGroups (localForm d) P x).card ≤ 7 :=
    fun x hx => stt_vanishing_groups_le_seven d h11 P hP (hX0 x hx)
  have hlow : 23 + 5 * (P.card - 9) ≤
      ∑ x ∈ X, poleBaseLengthCharge (sttVanishingGroups (localForm d) P x).card := by
    rcases (show P.card = 9 ∨ P.card = 10 ∨ P.card = 11 by omega) with h | h | h
    · have := charge_nine (T := sttVanishingGroups (localForm d) P) hSub hU hM h7 h
      omega
    · have := charge_ten (T := sttVanishingGroups (localForm d) P) hSub hU hM h7 h
      omega
    · have := charge_eleven (T := sttVanishingGroups (localForm d) P) hSub hU hM h7 h
      omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp haB1 with hB0 | hB0 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp haC1 with hC0 | hC0 <;>
  · rw [hB0] at hBsum hp1
    rw [hC0] at hCsum hp1
    norm_num at hBsum hCsum
    omega

/-- The graded pole bound excludes the wide case. -/
theorem zorn_no_eleven_label_wide_extras_of_graded (hG : ZornGradedPoleBound F) :
    ZornNoElevenLabelWideExtras F := by
  intro d W hW hWN h11 _ _
  obtain ⟨g, hg⟩ := zorn_singular_three_canonical_autotopy W hW hWN
  let d' := d.autotopyTransport g.symm
  have hS : subspaceSupport d'.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) =
      subspaceSupport d.a W := by
    ext i
    simp only [mem_subspaceSupport]
    constructor
    · rintro ⟨x, hx, hne⟩
      rw [← hg] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨w, hw, ?_⟩
      rw [autotopyTransport_a] at hne
      change dot (d.a i) (g.first.symm (g.first w)) ≠ 0 at hne
      rwa [LinearEquiv.symm_apply_apply] at hne
    · rintro ⟨w, hw, hne⟩
      refine ⟨g.first w, hg ▸ ⟨w, hw, rfl⟩, ?_⟩
      rw [autotopyTransport_a]
      change dot (d.a i) (g.first.symm (g.first w)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
  exact stt_canonical_eleven_false hG d' (by
    change (subspaceSupport d'.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F))).card = 11
    rw [hS]; exact h11)

/-- The twelve-label bound for totally singular three-spaces, from the graded pole bound. -/
theorem zorn_singular_three_uses_twelve_of_graded (hG : ZornGradedPoleBound F) :
    ZornSingularThreeUsesTwelve F :=
  zorn_singular_three_uses_twelve_of_no_wide_extras (zorn_no_eleven_label_wide_extras_of_graded hG)

end Canonical

end OctonionRank
