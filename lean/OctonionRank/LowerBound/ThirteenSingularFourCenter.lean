import OctonionRank.LowerBound.ThirteenSingularFourCases

/-! The factor planes of a nine-term wedge decomposition share a common line `F a`, and `a` is
proportional to no factor. Two summands with the same plane have exchanged factors, and the
quadrics of any seven summands span the quadric span. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A form vanishing on the common kernel of two forms is their combination. -/
theorem exists_coeffs_of_vanish (a b φ : Dual F (Vec 4 F))
    (h : ∀ x, a x = 0 → b x = 0 → φ x = 0) : ∃ α β : F, φ = α • a + β • b := by
  have hmem : φ ∈ Submodule.span F (Set.range ![a, b]) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact h x (by simpa using hx 0) (by simpa using hx 1)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; rfl⟩

/-- Pairwise meeting planes in a four-dimensional space share a line or lie in a hyperplane. -/
theorem planes_common_line_or_hyperplane {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hW : finrank F W = 4) {ι : Type*} [Nonempty ι]
    (Pl : ι → Submodule F W) (h2 : ∀ l, finrank F (Pl l) = 2)
    (hmeet : ∀ l m, finrank F ↥(Pl l ⊔ Pl m) ≤ 3) :
    (∃ a : W, a ≠ 0 ∧ ∀ l, a ∈ Pl l) ∨
      ∃ Hy : Submodule F W, finrank F Hy ≤ 3 ∧ ∀ l, Pl l ≤ Hy := by
  have hinf (l m : ι) : 1 ≤ finrank F ↥(Pl l ⊓ Pl m) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (Pl l) (Pl m)
    have := hmeet l m
    rw [h2, h2] at *
    omega
  have hne0 {S : Submodule F W} (hS : 1 ≤ finrank F S) : ∃ v ∈ S, v ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    rw [h, finrank_bot] at hS
    omega
  by_cases hall : ∀ l m, Pl l = Pl m
  · left
    obtain ⟨l₀⟩ := ‹Nonempty ι›
    obtain ⟨a, ha, ha0⟩ := hne0 (S := Pl l₀) (by rw [h2]; omega)
    exact ⟨a, ha0, fun l => by rw [hall l l₀]; exact ha⟩
  push Not at hall
  obtain ⟨l₁, l₂, h12⟩ := hall
  have hinf12 : finrank F ↥(Pl l₁ ⊓ Pl l₂) = 1 := by
    have h1 := hinf l₁ l₂
    have hle : finrank F ↥(Pl l₁ ⊓ Pl l₂) ≤ 2 := by
      rw [← h2 l₁]; exact Submodule.finrank_mono inf_le_left
    by_contra hne
    have h22 : finrank F ↥(Pl l₁ ⊓ Pl l₂) = 2 := by omega
    apply h12
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : Pl l₁ ⊓ Pl l₂ ≤ Pl l₁)
      (by rw [h22, h2])
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : Pl l₁ ⊓ Pl l₂ ≤ Pl l₂)
      (by rw [h22, h2])
    exact e1.symm.trans e2
  obtain ⟨a, ha, ha0⟩ := hne0 (S := Pl l₁ ⊓ Pl l₂) (by omega)
  have hline : Pl l₁ ⊓ Pl l₂ = Submodule.span F {a} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ha
    · rw [finrank_span_singleton ha0, hinf12]
  set Hy := Pl l₁ ⊔ Pl l₂ with hHy
  have hHy3 : finrank F Hy = 3 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (Pl l₁) (Pl l₂)
    rw [h2, h2, hinf12, ← hHy] at this
    omega
  have hclaim : ∀ l, a ∉ Pl l → Pl l ≤ Hy := by
    intro l hal
    obtain ⟨v₁, hv₁, hv₁0⟩ := hne0 (hinf l l₁)
    obtain ⟨v₂, hv₂, hv₂0⟩ := hne0 (hinf l l₂)
    rw [Submodule.mem_inf] at hv₁ hv₂
    have hv₁2 : v₁ ∉ Pl l₂ := by
      intro hv
      have hmem : v₁ ∈ Pl l₁ ⊓ Pl l₂ := Submodule.mem_inf.mpr ⟨hv₁.2, hv⟩
      rw [hline] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hv₁0 hc.symm
      apply hal
      have : a = c⁻¹ • v₁ := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hv₁.1
    have hind : LinearIndependent F ![v₁, v₂] := by
      rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hv₂0]
      intro c hc
      exact hv₁2 (hc ▸ Submodule.smul_mem _ c hv₂.2)
    have hspan : Submodule.span F (Set.range ![v₁, v₂]) = Pl l := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact hv₁.1
        · exact hv₂.1
      · rw [finrank_span_eq_card hind, Fintype.card_fin, h2]
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.mem_sup_left hv₁.2
    · exact Submodule.mem_sup_right hv₂.2
  by_cases hcommon : ∀ l, a ∈ Pl l
  · exact Or.inl ⟨a, ha0, hcommon⟩
  right
  push Not at hcommon
  obtain ⟨l₃, hl₃⟩ := hcommon
  have h3Hy := hclaim l₃ hl₃
  refine ⟨Hy, by omega, fun l => ?_⟩
  by_cases hal : a ∈ Pl l
  · by_contra hnot
    have hsup : finrank F ↥(Pl l ⊔ Hy) = 4 := by
      have hle : finrank F ↥(Pl l ⊔ Hy) ≤ 4 := by rw [← hW]; exact Submodule.finrank_le _
      have hlt : finrank F Hy < finrank F ↥(Pl l ⊔ Hy) := by
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne le_sup_right (fun h => hnot (h ▸ le_sup_left))
      omega
    have hinfHy : finrank F ↥(Pl l ⊓ Hy) = 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (Pl l) Hy
      rw [h2, hsup, hHy3] at this
      omega
    have haHy : a ∈ Pl l ⊓ Hy :=
      Submodule.mem_inf.mpr ⟨hal, Submodule.mem_sup_left (Submodule.mem_inf.mp ha).1⟩
    have hline' : Pl l ⊓ Hy = Submodule.span F {a} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr haHy
      · rw [finrank_span_singleton ha0, hinfHy]
    obtain ⟨w, hw, hw0⟩ := hne0 (hinf l l₃)
    rw [Submodule.mem_inf] at hw
    have hwHy : w ∈ Pl l ⊓ Hy := Submodule.mem_inf.mpr ⟨hw.1, h3Hy hw.2⟩
    rw [hline'] at hwHy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwHy
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hw0 hc.symm
    apply hl₃
    have : a = c⁻¹ • w := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hw.2
  · exact hclaim l hal

/-- Frobenius independence of squares for linear forms on an arbitrary space. -/
theorem squares_relation_eq_zero [CharP F 2] [IsAlgClosed F] {V : Type*} [AddCommGroup V]
    [Module F V] {κ : Type*} [Fintype κ] (s : κ → Dual F V) (hs : LinearIndependent F s)
    (c : κ → F) (h : ∀ x, ∑ k, c k * (s k x * s k x) = 0) (k : κ) : c k = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  choose d hd using fun k => IsAlgClosed.exists_pow_nat_eq (c k) (n := 2) (by norm_num)
  have hzero : ∑ j, d j • s j = 0 := by
    refine LinearMap.ext fun x => ?_
    have hsq : (∑ j, d j * s j x) ^ 2 = 0 := by
      rw [sum_pow_char, ← h x]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hd j]
      ring
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    exact pow_eq_zero_iff two_ne_zero |>.mp hsq
  have := (Fintype.linearIndependent_iff.mp hs) d hzero k
  rw [← hd k, this]
  ring

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

/-- The factor planes of a nine-term wedge decomposition share a common line. -/
theorem exists_center [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) :
    ∃ a : Dual F (Vec 4 F), a ≠ 0 ∧ ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Pl (l : ι) : Submodule F (Dual F (Vec 4 F)) := Submodule.span F (Set.range ![E.a l, E.b l])
  have h2 : ∀ l, finrank F (Pl l) = 2 := fun l => by
    rw [finrank_span_eq_card ((E.not_isSquare_iff hc l).mp (E.not_isSquare hc l)), Fintype.card_fin]
  have hmeet : ∀ l m, finrank F ↥(Pl l ⊔ Pl m) ≤ 3 := by
    intro l m
    have hle : Pl l ⊔ Pl m ≤ Submodule.span F (Set.range ![E.a l, E.b l, E.a m, E.b m]) := by
      apply sup_le <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩ <;> fin_cases k
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    have h4 := finrank_range_le_card (R := F) (b := ![E.a l, E.b l, E.a m, E.b m])
    rw [Fintype.card_fin] at h4
    change finrank F (Submodule.span F (Set.range ![E.a l, E.b l, E.a m, E.b m])) ≤ 4 at h4
    have hne : finrank F (Submodule.span F (Set.range ![E.a l, E.b l, E.a m, E.b m])) ≠ 4 := by
      intro h4'
      apply E.planes_meet hc l m
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact h4'.symm
    have := Submodule.finrank_mono hle
    omega
  have hW : finrank F (Dual F (Vec 4 F)) = 4 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rcases planes_common_line_or_hyperplane hW Pl h2 hmeet with ⟨a, ha0, ha⟩ | ⟨Hy, hHy, hle⟩
  · refine ⟨a, ha0, fun l => ?_⟩
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (ha l)
    exact ⟨c 0, c 1, by rw [← hc', Fin.sum_univ_two]; rfl⟩
  · exfalso
    obtain ⟨K, hK, hKa⟩ := exists_common_kernel (fun φ : Hy => φ.1) (d := 1) (by
      have : Submodule.span F (Set.range fun φ : Hy => φ.1) = Hy := by
        simp
      rw [this]
      omega)
    obtain ⟨x, hxK, hx0⟩ := exists_mem_ne_zero_of_finrank hK
    obtain ⟨y, hy⟩ := exists_not_mem_span_singleton x
    apply E.not_all_dyads_vanish (pair_independent_of_not_mem' hx0 hy)
    intro l
    have hmem : E.a l ∈ Hy := hle l (Submodule.subset_span ⟨0, rfl⟩)
    rw [hKa x hxK ⟨E.a l, hmem⟩, zero_mul]

/-- No first factor is proportional to a common line of the factor planes. -/
theorem first_ne_smul_center [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (a : Dual F (Vec 4 F)) (ha : a ≠ 0) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l)
    (l₀ : ι) (c : F) : E.a l₀ ≠ c • a := by
  classical
  intro hl0
  choose σ τ hστ using hcen
  let K := LinearMap.ker a
  have hK : finrank F K = 3 := by
    show finrank F (LinearMap.ker a) = 3
    have h := LinearMap.finrank_range_add_finrank_ker a
    have hr : finrank F (LinearMap.range a) = 1 := by
      have hsurj : LinearMap.range a = ⊤ := by
        obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
          by_contra hall
          push Not at hall
          exact ha (LinearMap.ext hall)
        rw [LinearMap.range_eq_top]
        intro t
        exact ⟨(t / a v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
      rw [hsurj, finrank_top, Module.finrank_self]
    rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hKl : ∀ l, ∀ x ∈ K, σ l * E.a l x + τ l * E.b l x = 0 := by
    intro l x hx
    have := congrArg (fun φ : Dual F (Vec 4 F) => φ x) (hστ l)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact hx
  let G := {l // σ l ≠ 0 ∧ τ l ≠ 0}
  let g : G → Dual F K := fun l => (E.a l.1).domRestrict K
  have hclaim : ∃ x ∈ K, x ≠ 0 ∧ ∀ l : G, E.a l.1 x = 0 := by
    by_cases hsp : finrank F (Submodule.span F (Set.range g)) ≤ 2
    · have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span F (Set.range g))
      rw [hK] at h
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := (Submodule.span F (Set.range g)).dualCoannihilator) (by
          intro hbot
          rw [hbot, finrank_bot] at h
          omega)
      rw [Submodule.mem_dualCoannihilator] at hx
      refine ⟨x.1, x.2, fun h0 => hx0 (Subtype.ext h0), fun l => ?_⟩
      exact hx (g l) (Submodule.subset_span ⟨l, rfl⟩)
    · push Not at hsp
      obtain ⟨s, hs⟩ := exists_independent_subfamily g (m := 3) hsp
      exfalso
      let q : Fin 4 → diagonalProductSpan E.a E.b :=
        ![⟨E.f l₀, E.f_mem l₀⟩, ⟨E.f (s 0).1, E.f_mem _⟩, ⟨E.f (s 1).1, E.f_mem _⟩,
          ⟨E.f (s 2).1, E.f_mem _⟩]
      have hq : ¬ LinearIndependent F q := by
        intro hli
        have := hli.fintype_card_le_finrank
        rw [E.diagonal_finrank hc, Fintype.card_fin] at this
        omega
      obtain ⟨d, hd, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hq
      have hdx (x : Vec 4 F) : d 0 * E.f l₀ x + d 1 * E.f (s 0).1 x + d 2 * E.f (s 1).1 x +
          d 3 * E.f (s 2).1 x = 0 := by
        have := congrArg (fun r : diagonalProductSpan E.a E.b => (r : Vec 4 F → F) x) hd
        simpa [q, Fin.sum_univ_four] using this
      have hf0 (x : Vec 4 F) (hx : x ∈ K) : E.f l₀ x = 0 := by
        simp only [f, hl0, LinearMap.smul_apply, smul_eq_mul]
        rw [show a x = 0 from hx]
        ring
      have hfG (l : G) (x : Vec 4 F) (hx : x ∈ K) :
          E.f l.1 x = -(σ l.1 / τ l.1) * (E.a l.1 x * E.a l.1 x) := by
        have h1 := hKl l.1 x hx
        have hb : E.b l.1 x = -(σ l.1 / τ l.1) * E.a l.1 x := by
          field_simp [l.2.2]
          linear_combination h1
        simp only [f, hb]
        ring
      have hrel : ∀ x : K, ∑ m : Fin 3, (d m.succ * (-(σ (s m).1 / τ (s m).1))) *
          (g (s m) x * g (s m) x) = 0 := by
        intro x
        have := hdx x.1
        rw [hf0 x.1 x.2, hfG _ x.1 x.2, hfG _ x.1 x.2, hfG _ x.1 x.2] at this
        simp only [Fin.sum_univ_three, g, LinearMap.domRestrict_apply]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [show (2 : Fin 3).succ = 3 from rfl]
        linear_combination this
      have hzero := squares_relation_eq_zero (fun m => g (s m)) hs _ hrel
      have hd123 : ∀ m : Fin 3, d m.succ = 0 := by
        intro m
        have := hzero m
        have hστ' := (s m).2
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso
          rw [neg_eq_zero, div_eq_zero_iff] at h
          rcases h with h | h
          · exact hστ'.1 h
          · exact hστ'.2 h
      have e1 : d 1 = 0 := hd123 0
      have e2 : d 2 = 0 := hd123 1
      have e3 : d 3 = 0 := hd123 2
      have hd0 : d 0 = 0 := by
        have hfne : E.f l₀ ≠ 0 := product_diagonal_ne_zero (E.a l₀) (E.b l₀)
          (E.factors_ne_zero hc l₀).1 (E.factors_ne_zero hc l₀).2
        by_contra hd0
        apply hfne
        funext x
        have := hdx x
        rw [e1, e2, e3] at this
        simp only [zero_mul, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hd0
      apply hk
      fin_cases k
      · exact hd0
      · exact e1
      · exact e2
      · exact e3
  obtain ⟨x, hxK, hx0, hxG⟩ := hclaim
  obtain ⟨y, hyK, hy⟩ := exists_mem_not_mem_span_singleton (by omega : 2 ≤ finrank F K) x
  apply E.not_all_dyads_vanish (pair_independent_of_not_mem' hx0 hy)
  intro l
  by_cases hσ : σ l = 0
  · have hτ : τ l ≠ 0 := by
      intro hτ
      apply ha
      rw [hστ l, hσ, hτ, zero_smul, zero_smul, add_zero]
    have := hKl l y hyK
    rw [hσ, zero_mul, zero_add] at this
    rw [(mul_eq_zero.mp this).resolve_left hτ, mul_zero]
  · by_cases hτ : τ l = 0
    · have := hKl l x hxK
      rw [hτ, zero_mul, add_zero] at this
      rw [(mul_eq_zero.mp this).resolve_left hσ, zero_mul]
    · rw [hxG ⟨l, hσ, hτ⟩, zero_mul]

/-- No second factor is proportional to a common line of the factor planes. -/
theorem second_ne_smul_center [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (a : Dual F (Vec 4 F)) (ha : a ≠ 0) (hcen : ∀ l, ∃ σ τ : F, a = σ • E.a l + τ • E.b l)
    (l₀ : ι) (c : F) : E.b l₀ ≠ c • a := by
  apply E.transpose.first_ne_smul_center hc a ha (fun l => ?_) l₀ c
  obtain ⟨σ, τ, h⟩ := hcen l
  exact ⟨τ, σ, by rw [h, add_comm]; rfl⟩

/-- Distinct summand dyads are not proportional. -/
theorem dyad_ne_smul (hc : Fintype.card ι = 9) {i i₀ : ι} (hne : i ≠ i₀) (c : F) :
    bilinearProduct (E.a i) (E.b i) ≠ c • bilinearProduct (E.a i₀) (E.b i₀) := by
  classical
  intro h
  have hli := E.dyads_independent hc
  rw [Fintype.linearIndependent_iffₛ] at hli
  have := hli (Pi.single i 1) (c • Pi.single i₀ 1) (by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    rw [Finset.sum_eq_single i₀ (fun l _ hl => by simp [hl]) (by simp)]
    simp [h]) i
  simp [hne] at this

/-- A summand whose factors vanish on the common kernel of another summand has the factors of
that summand in exchanged order. -/
theorem same_plane_swapped [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) {i₀ i : ι}
    (hne : i ≠ i₀) (ha : ∀ x, E.a i₀ x = 0 → E.b i₀ x = 0 → E.a i x = 0)
    (hb : ∀ x, E.a i₀ x = 0 → E.b i₀ x = 0 → E.b i x = 0) :
    (∃ β : F, E.a i = β • E.b i₀) ∧ (∃ γ : F, E.b i = γ • E.a i₀) := by
  classical
  have h2 : (2 : F) = 0 := two_eq_zero_of_charTwo
  obtain ⟨α, β, hab⟩ := exists_coeffs_of_vanish _ _ _ ha
  obtain ⟨γ, δ, hgd⟩ := exists_coeffs_of_vanish _ _ _ hb
  obtain ⟨n, hn⟩ := E.exists_three_polars hc
  have hquad := E.quadric_eq_zero_of_polar hc n hn
    (Pi.single i 1 - (α * δ + β * γ) • Pi.single i₀ 1) (by
      intro x y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
      rw [Finset.sum_eq_single i₀ (fun l _ hl => by simp [hl]) (by simp)]
      simp only [Pi.single_eq_same, one_mul, mul_one, P, productPolar, hab, hgd,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination (α * γ * E.a i₀ x * E.a i₀ y + β * δ * E.b i₀ x * E.b i₀ y) * h2)
  have hsq : ∀ x, ∑ k : Fin 2, (![α * γ, β * δ] k) *
      ((![E.a i₀, E.b i₀] k) x * (![E.a i₀, E.b i₀] k) x) = 0 := by
    intro x
    have := hquad x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at this
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)] at this
    rw [Finset.sum_eq_single i₀ (fun l _ hl => by simp [hl]) (by simp)] at this
    simp only [Pi.single_eq_same, one_mul, mul_one, hab, hgd, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at this
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination this
  have hind := (E.not_isSquare_iff hc i₀).mp (E.not_isSquare hc i₀)
  have hαγ : α * γ = 0 := by simpa using squares_relation_eq_zero _ hind _ hsq 0
  have hβδ : β * δ = 0 := by simpa using squares_relation_eq_zero _ hind _ hsq 1
  have hai := (E.factors_ne_zero hc i).1
  have hbi := (E.factors_ne_zero hc i).2
  rcases mul_eq_zero.mp hαγ with hα | hγ
  · have hβ : β ≠ 0 := by
      rintro rfl
      apply hai
      rw [hab, hα, zero_smul, zero_smul, add_zero]
    have hδ : δ = 0 := (mul_eq_zero.mp hβδ).resolve_left hβ
    refine ⟨⟨β, by rw [hab, hα, zero_smul, zero_add]⟩, ⟨γ, by rw [hgd, hδ, zero_smul, add_zero]⟩⟩
  · exfalso
    have hδ : δ ≠ 0 := by
      rintro rfl
      apply hbi
      rw [hgd, hγ, zero_smul, zero_smul, add_zero]
    have hβ : β = 0 := (mul_eq_zero.mp hβδ).resolve_right hδ
    apply E.dyad_ne_smul hc hne (α * δ)
    rw [hab, hgd, hβ, hγ]
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [zero_smul, add_zero, zero_add, bilinearProduct_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- Seven summands whose first factors vanish at one nonzero vector are impossible. -/
theorem seven_vanishing_impossible (hc : Fintype.card ι = 9) {i₀ i₁ : ι} {x : Vec 4 F}
    (hx : x ≠ 0) (h : ∀ l, l ≠ i₀ → l ≠ i₁ → E.a l x = 0) : False := by
  classical
  have hle := E.first_vanishing_card_le hc hx
  have hsub : Finset.univ.filter (fun l => l ≠ i₀ ∧ l ≠ i₁) ⊆
      Finset.univ.filter (fun l => E.a l x = 0) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact h l hl.1 hl.2
  have hcard : 7 ≤ (Finset.univ.filter (fun l => l ≠ i₀ ∧ l ≠ i₁)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l => l ≠ i₀ ∧ l ≠ i₁)
    have h2 : (Finset.univ.filter fun l => ¬ (l ≠ i₀ ∧ l ≠ i₁)) ⊆ {i₀, i₁} := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hl
      rcases hl with rfl | rfl <;> simp
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_le_two (a := i₀) (b := i₁)
    rw [Finset.card_univ, hc] at h1
    omega
  have := Finset.card_le_card hsub
  omega

/-- The quadrics of any seven summands span the quadric span: two prescribed coefficients
extend to a linear relation among all nine quadrics. -/
theorem exists_quadric_relation [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (t₀ t₁ : F) :
    ∃ h : ι → F, (∀ x, ∑ l, h l * (E.a l x * E.b l x) = 0) ∧ h i₀ = t₀ ∧ h i₁ = t₁ := by
  classical
  let S := {l // l ≠ i₀ ∧ l ≠ i₁}
  have hn : ∃ n : Fin 3 → S, LinearIndependent F fun k => E.P (n k).1 := by
    by_contra h3
    by_cases h2 : ∃ n : Fin 2 → S, LinearIndependent F fun k => E.P (n k).1
    · obtain ⟨n, hn⟩ := h2
      have hcoef : ∀ l : S, ∃ σ τ : F, E.P l.1 = σ • E.P (n 0).1 + τ • E.P (n 1).1 := by
        intro l
        have hmem : E.P l.1 ∈ Submodule.span F (Set.range fun k => E.P (n k).1) := by
          by_contra hnot
          apply h3
          refine ⟨Fin.cons l n, ?_⟩
          have := linearIndependent_finCons.mpr ⟨hn, hnot⟩
          convert this using 1
          funext k
          refine Fin.cases rfl (fun k => rfl) k
        obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
        exact ⟨c 0, c 1, by rw [← hc', Fin.sum_univ_two]⟩
      obtain ⟨x, hx0, hx⟩ := common_kernel_of_dependent _ (E.planes_meet hc (n 0).1 (n 1).1)
      apply E.seven_vanishing_impossible hc hx0 (i₀ := i₀) (i₁ := i₁)
      intro l hl0 hl1
      obtain ⟨σ, τ, hst⟩ := hcoef ⟨l, hl0, hl1⟩
      refine (productPolar_radical ((E.not_isSquare_iff hc l).mp (E.not_isSquare hc l))
        (fun w => ?_)).1
      change E.P l w x = 0
      rw [hst]
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have h3 := hx 3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
      simp [E.P_apply_of_kernel h0 h1, E.P_apply_of_kernel h2 h3]
    · have hS : Nonempty S := by
        by_contra hS
        rw [not_nonempty_iff] at hS
        have : Fintype.card S = 0 := Fintype.card_eq_zero
        have h7 : 7 ≤ Fintype.card S := by
          rw [Fintype.card_subtype]
          have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun l => l ≠ i₀ ∧ l ≠ i₁)
          have h2 : (Finset.univ.filter fun l => ¬ (l ≠ i₀ ∧ l ≠ i₁)) ⊆ {i₀, i₁} := by
            intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hl
            rcases hl with rfl | rfl <;> simp
          have h3 := Finset.card_le_card h2
          have h4 := Finset.card_le_two (a := i₀) (b := i₁)
          rw [Finset.card_univ, hc] at h1
          omega
        omega
      obtain ⟨l₁⟩ := hS
      have hP1 := E.P_ne_zero_of_not_square hc (E.not_isSquare hc l₁.1)
      have hprop : ∀ l : S, ∃ c : F, E.P l.1 = c • E.P l₁.1 := by
        intro l
        by_contra hne'
        push Not at hne'
        apply h2
        refine ⟨![l₁, l], ?_⟩
        have : LinearIndependent F ![E.P l₁.1, E.P l.1] :=
          (LinearIndependent.pair_iff' hP1).mpr (fun c hc' => hne' c hc'.symm)
        convert this using 1
        funext k
        fin_cases k <;> rfl
      obtain ⟨K, hK, hKa⟩ := exists_common_kernel ![E.a l₁.1, E.b l₁.1] (d := 2) (by
        have hle := finrank_range_le_card (R := F) (b := ![E.a l₁.1, E.b l₁.1])
        rw [Fintype.card_fin] at hle
        change finrank F (Submodule.span F (Set.range ![E.a l₁.1, E.b l₁.1])) ≤ 2 at hle
        omega)
      obtain ⟨x, hxK, hx0⟩ := exists_mem_ne_zero_of_finrank (by omega : 1 ≤ finrank F K)
      have ha1 : E.a l₁.1 x = 0 := by simpa using hKa x hxK 0
      have hb1 : E.b l₁.1 x = 0 := by simpa using hKa x hxK 1
      apply E.seven_vanishing_impossible hc hx0 (i₀ := i₀) (i₁ := i₁)
      intro l hl0 hl1
      obtain ⟨c, hc'⟩ := hprop ⟨l, hl0, hl1⟩
      refine (productPolar_radical ((E.not_isSquare_iff hc l).mp (E.not_isSquare hc l))
        (fun w => ?_)).1
      change E.P l w x = 0
      rw [hc', Pi.smul_apply, Pi.smul_apply, E.P_apply_of_kernel ha1 hb1, smul_zero]
  obtain ⟨n, hn⟩ := hn
  have hall : ∀ l, E.P l ∈ Submodule.span F (Set.range fun k => E.P (n k).1) := by
    intro l
    by_contra hl
    have h4 := linearIndependent_finCons.mpr ⟨hn, hl⟩
    have := E.square_polar_card_le hc (Fin.elim0) (Fin.cons l fun k => (n k).1)
      (fun m => m.elim0) linearIndependent_empty_type (by
        convert h4 using 1
        funext k
        refine Fin.cases rfl (fun k => rfl) k)
    omega
  have hmem : t₀ • E.P i₀ + t₁ • E.P i₁ ∈ Submodule.span F (Set.range fun k => E.P (n k).1) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hall i₀)) (Submodule.smul_mem _ _ (hall i₁))
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  let h : ι → F := fun l => (if l = i₀ then t₀ else 0) + (if l = i₁ then t₁ else 0) -
    ∑ k, if l = (n k).1 then e k else 0
  have hn0 (k : Fin 3) : (n k).1 ≠ i₀ := (n k).2.1
  have hn1 (k : Fin 3) : (n k).1 ≠ i₁ := (n k).2.2
  refine ⟨h, ?_, ?_, ?_⟩
  · apply E.quadric_eq_zero_of_polar hc (fun k => (n k).1) hn h
    intro x y
    have hev := congrFun (congrFun he x) y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hev
    simp only [h, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hev]
    ring
  · simp [h, hne, fun k => (hn0 k).symm]
  · simp [h, hne.symm, fun k => (hn1 k).symm]

end WedgeDecomposition

end OctonionRank
