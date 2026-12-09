import OctonionRank.LowerBound.ThirteenSingularFourPlanes

/-! The polar forms of a nine-term wedge decomposition span three dimensions, no summand is
square, and any two factor planes meet. Spans of at most two dimensions lead to a pair of
vectors annihilating every summand dyad. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Linear forms spanning at most `4 - d` dimensions have a common kernel of dimension `d`. -/
theorem exists_common_kernel {κ : Type*} (g : κ → Dual F (Vec 4 F)) {d : ℕ}
    (hd : finrank F (Submodule.span F (Set.range g)) + d ≤ 4) :
    ∃ K : Submodule F (Vec 4 F), d ≤ finrank F K ∧ ∀ x ∈ K, ∀ k, g k x = 0 := by
  refine ⟨(Submodule.span F (Set.range g)).dualCoannihilator, ?_, ?_⟩
  · have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (Submodule.span F (Set.range g))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  · intro x hx k
    rw [Submodule.mem_dualCoannihilator] at hx
    exact hx _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_mem_not_mem_span_singleton {K : Submodule F (Vec 4 F)} (hK : 2 ≤ finrank F K)
    (y : Vec 4 F) : ∃ x ∈ K, x ∉ Submodule.span F {y} := by
  by_contra h
  push Not at h
  have hle := Submodule.finrank_mono (show K ≤ Submodule.span F {y} from h)
  have h1 : finrank F (Submodule.span F {y}) ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [finrank_span_singleton hy]
  omega

theorem exists_mem_ne_zero_of_finrank {K : Submodule F (Vec 4 F)} (hK : 1 ≤ finrank F K) :
    ∃ x ∈ K, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro h
  rw [h, finrank_bot] at hK
  omega

theorem pair_independent_of_not_mem {x y : Vec 4 F} (hy : y ≠ 0)
    (hx : x ∉ Submodule.span F {y}) : LinearIndependent F ![x, y] := by
  rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hy]
  intro c hc
  exact hx (hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y))

theorem exists_not_mem_span_singleton (y : Vec 4 F) : ∃ x : Vec 4 F, x ∉ Submodule.span F {y} := by
  obtain ⟨x, -, hx⟩ := exists_mem_not_mem_span_singleton (K := ⊤) (by simp) y
  exact ⟨x, hx⟩

/-- A family of linear forms of span dimension at least `m` contains `m` independent members. -/
theorem exists_independent_subfamily {M : Type*} [AddCommGroup M] [Module F M] {κ : Type*}
    [Finite κ] (g : κ → M) {m : ℕ}
    (hm : m ≤ finrank F (Submodule.span F (Set.range g))) :
    ∃ s : Fin m → κ, LinearIndependent F (fun k => g (s k)) := by
  obtain ⟨κ', g', hinj, hspan, hli⟩ := exists_linearIndependent' F g
  have : Finite κ' := Finite.of_injective g' hinj
  let : Fintype κ' := Fintype.ofFinite κ'
  have hcard : finrank F (Submodule.span F (Set.range g)) = Fintype.card κ' := by
    rw [← hspan, finrank_span_eq_card hli]
  have hmk : m ≤ Fintype.card κ' := hcard ▸ hm
  let e := Fintype.equivFin κ'
  refine ⟨fun k => g' (e.symm (Fin.castLE hmk k)), ?_⟩
  exact hli.comp (fun k => e.symm (Fin.castLE hmk k))
    (e.symm.injective.comp (Fin.castLE_injective _))

theorem common_kernel_of_dependent (g : Fin 4 → Dual F (Vec 4 F))
    (hg : ¬ LinearIndependent F g) : ∃ x : Vec 4 F, x ≠ 0 ∧ ∀ k, g k x = 0 := by
  have hlt : finrank F (Submodule.span F (Set.range g)) + 1 ≤ 4 := by
    have hle := finrank_range_le_card (R := F) (b := g)
    rw [Fintype.card_fin] at hle
    change finrank F (Submodule.span F (Set.range g)) ≤ 4 at hle
    have hne : finrank F (Submodule.span F (Set.range g)) ≠ 4 := by
      intro h4
      apply hg
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact h4.symm
    omega
  obtain ⟨K, hK, hKg⟩ := exists_common_kernel g hlt
  obtain ⟨x, hxK, hx0⟩ := exists_mem_ne_zero_of_finrank hK
  exact ⟨x, hx0, hKg x hxK⟩

theorem pair_independent_of_not_mem' {x y : Vec 4 F} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span F {x}) : LinearIndependent F ![x, y] :=
  LinearIndependent.pair_symm_iff.mp (pair_independent_of_not_mem hx hy)

theorem linearIndependent_single {M : Type*} [AddCommGroup M] [Module F M] {x : M}
    (hx : x ≠ 0) : LinearIndependent F ![x] := by
  rw [linearIndependent_unique_iff]
  simpa using hx

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

theorem P_ne_zero_of_not_square (hc : Fintype.card ι = 9) {l : ι} (hl : ¬ E.IsSquare l) :
    E.P l ≠ 0 := by
  intro h0
  have hind := (E.not_isSquare_iff hc l).mp hl
  apply (E.factors_ne_zero hc l).1
  refine LinearMap.ext fun x => ?_
  have := productPolar_radical hind (v := x) (fun w => by
    have := congrFun (congrFun h0 w) x
    simpa [P] using this)
  simpa using this.1

theorem P_apply_of_kernel {m : ι} {x : Vec 4 F} (ha : E.a m x = 0) (hb : E.b m x = 0)
    (w : Vec 4 F) : E.P m w x = 0 := by
  simp [P, productPolar, ha, hb]

theorem false_of_all_square [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (h : ∀ l, E.IsSquare l) : False := by
  have hspan : finrank F (Submodule.span F (Set.range E.a)) ≤ 3 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs⟩ := exists_independent_subfamily E.a (m := 4) hgt
    have := E.square_polar_card_le hc s (Fin.elim0) (fun k => h _) hs
      (linearIndependent_empty_type)
    omega
  obtain ⟨K, hK, hKa⟩ := exists_common_kernel E.a (d := 1) (by omega)
  obtain ⟨x, hxK, hx0⟩ := exists_mem_ne_zero_of_finrank hK
  obtain ⟨y, hy⟩ := exists_not_mem_span_singleton x
  apply E.not_all_dyads_vanish (pair_independent_of_not_mem' hx0 hy)
  intro l
  rw [hKa x hxK l, zero_mul]

theorem false_of_polar_rank_one [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (l₀ : ι) (hl₀ : ¬ E.IsSquare l₀)
    (h2 : ¬ ∃ n : Fin 2 → ι, LinearIndependent F fun k => E.P (n k)) : False := by
  have hP0 := E.P_ne_zero_of_not_square hc hl₀
  have hprop : ∀ l, ¬ E.IsSquare l → ∃ c : F, E.P l = c • E.P l₀ := by
    intro l _
    by_contra hne
    push Not at hne
    apply h2
    refine ⟨![l₀, l], ?_⟩
    have : LinearIndependent F ![E.P l₀, E.P l] :=
      (LinearIndependent.pair_iff' hP0).mpr (fun c hc => hne c hc.symm)
    convert this using 1
    funext k
    fin_cases k <;> rfl
  have hspan : finrank F (Submodule.span F
      (Set.range fun l : {l // E.IsSquare l} => E.a l.1)) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs⟩ := exists_independent_subfamily
      (fun l : {l // E.IsSquare l} => E.a l.1) (m := 3) hgt
    have := E.square_polar_card_le hc (fun k => (s k).1) ![l₀] (fun k => (s k).2) hs
      (by simpa using linearIndependent_single (F := F) hP0)
    omega
  obtain ⟨Ksq, hKsq, hKsqa⟩ := exists_common_kernel
    (fun l : {l // E.IsSquare l} => E.a l.1) (d := 2) (by omega)
  obtain ⟨y, hyK, hy0⟩ := exists_mem_ne_zero_of_finrank (by omega : 1 ≤ finrank F Ksq)
  obtain ⟨K0, hK0, hK0a⟩ := exists_common_kernel ![E.a l₀, E.b l₀] (d := 2) (by
    have hle := finrank_range_le_card (R := F) (b := ![E.a l₀, E.b l₀])
    rw [Fintype.card_fin] at hle
    change finrank F (Submodule.span F (Set.range ![E.a l₀, E.b l₀])) ≤ 2 at hle
    omega)
  obtain ⟨x, hxK, hxy⟩ := exists_mem_not_mem_span_singleton hK0 y
  apply E.not_all_dyads_vanish (pair_independent_of_not_mem hy0 hxy)
  intro l
  by_cases hl : E.IsSquare l
  · obtain ⟨γ, hγ⟩ := hl
    have hay : E.a l y = 0 := hKsqa y hyK ⟨l, ⟨γ, hγ⟩⟩
    rw [hγ, LinearMap.smul_apply, hay, smul_zero, mul_zero]
  · obtain ⟨c, hc'⟩ := hprop l hl
    have ha := hK0a x hxK 0
    have hb := hK0a x hxK 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    have hrad := productPolar_radical ((E.not_isSquare_iff hc l).mp hl) (v := x) (fun w => by
      have := congrFun (congrFun hc' w) x
      change E.P l w x = 0
      rw [this, Pi.smul_apply, Pi.smul_apply, E.P_apply_of_kernel ha hb, smul_zero])
    rw [hrad.1, zero_mul]

theorem square_proportional [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (n : Fin 2 → ι) (hn : LinearIndependent F fun k => E.P (n k)) {l l' : ι}
    (hl : E.IsSquare l) (hl' : E.IsSquare l') : ∃ c : F, E.a l' = c • E.a l := by
  by_contra hne
  push Not at hne
  have hli : LinearIndependent F ![E.a l, E.a l'] :=
    (LinearIndependent.pair_iff' (E.factors_ne_zero hc l).1).mpr (fun c hc' => hne c hc'.symm)
  have := E.square_polar_card_le hc ![l, l'] n
    (fun k => by fin_cases k; exacts [hl, hl'])
    (by convert hli using 1; funext k; fin_cases k <;> rfl) hn
  omega

theorem false_of_polar_rank_two [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (n : Fin 2 → ι) (hn : LinearIndependent F fun k => E.P (n k))
    (h3 : ¬ ∃ n : Fin 3 → ι, LinearIndependent F fun k => E.P (n k)) : False := by
  have hcoef : ∀ l, ∃ σ τ : F, E.P l = σ • E.P (n 0) + τ • E.P (n 1) := by
    intro l
    have hmem : E.P l ∈ Submodule.span F (Set.range fun k => E.P (n k)) := by
      by_contra hnot
      apply h3
      refine ⟨Fin.cons l n, ?_⟩
      have := linearIndependent_finCons.mpr ⟨hn, hnot⟩
      convert this using 1
      funext k
      refine Fin.cases rfl (fun k => rfl) k
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    exact ⟨c 0, c 1, by rw [← hc', Fin.sum_univ_two]⟩
  set i := n 0
  set j := n 1
  have hPx {l : ι} {x : Vec 4 F} (hi : E.a i x = 0 ∧ E.b i x = 0) (hj : E.a j x = 0 ∧ E.b j x = 0)
      (w : Vec 4 F) : E.P l w x = 0 := by
    obtain ⟨σ, τ, hst⟩ := hcoef l
    rw [hst]
    simp [E.P_apply_of_kernel hi.1 hi.2, E.P_apply_of_kernel hj.1 hj.2]
  by_cases hcomp : LinearIndependent F ![E.a i, E.b i, E.a j, E.b j]
  · obtain ⟨v, hv⟩ := exists_dual_vectors _ hcomp
    have hai (m : Fin 4) : E.a i (v m) = if 0 = m then 1 else 0 := by simpa using hv 0 m
    have hbi (m : Fin 4) : E.b i (v m) = if 1 = m then 1 else 0 := by simpa using hv 1 m
    have haj (m : Fin 4) : E.a j (v m) = if 2 = m then 1 else 0 := by simpa using hv 2 m
    have hbj (m : Fin 4) : E.b j (v m) = if 3 = m then 1 else 0 := by simpa using hv 3 m
    have hmix : ∀ l, E.P l (v 0) (v 2) = 0 ∧ E.P l (v 0) (v 3) = 0 ∧
        E.P l (v 1) (v 2) = 0 ∧ E.P l (v 1) (v 3) = 0 := by
      intro l
      obtain ⟨σ, τ, hst⟩ := hcoef l
      rw [hst]
      simp [P, productPolar, hai, hbi, haj, hbj]
    by_cases hex : ∃ l₀, E.IsSquare l₀
    · obtain ⟨l₀, hl₀⟩ := hex
      by_cases hz : E.a l₀ (v 1) = 0 ∧ E.a l₀ (v 0) = 0
      · refine E.complementary_mixed_zero hc i j v hv hmix 1 0 (Or.inl one_ne_zero) ?_
        intro l hl
        obtain ⟨c, hc'⟩ := E.square_proportional hc n hn hl₀ hl
        rw [hc']
        simp [hz.2]
      · refine E.complementary_mixed_zero hc i j v hv hmix (E.a l₀ (v 1)) (-E.a l₀ (v 0))
          (by
            rcases not_and_or.mp hz with h | h
            · exact Or.inl h
            · exact Or.inr (neg_ne_zero.mpr h)) ?_
        intro l hl
        obtain ⟨c, hc'⟩ := E.square_proportional hc n hn hl₀ hl
        rw [hc']
        simp only [LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
        ring
    · push Not at hex
      exact E.complementary_mixed_zero hc i j v hv hmix 1 0 (Or.inl one_ne_zero)
        (fun l hl => absurd hl (hex l))
  · obtain ⟨x, hx0, hx⟩ := common_kernel_of_dependent _ hcomp
    have hi : E.a i x = 0 ∧ E.b i x = 0 := ⟨by simpa using hx 0, by simpa using hx 1⟩
    have hj : E.a j x = 0 ∧ E.b j x = 0 := ⟨by simpa using hx 2, by simpa using hx 3⟩
    have hns : ∀ l, ¬ E.IsSquare l → E.a l x = 0 := fun l hl =>
      (productPolar_radical ((E.not_isSquare_iff hc l).mp hl) (hPx hi hj)).1
    by_cases hex : ∃ l₀, E.IsSquare l₀ ∧ E.a l₀ x ≠ 0
    · obtain ⟨l₀, hl₀, -⟩ := hex
      obtain ⟨K, hK, hKa⟩ := exists_common_kernel ![E.a l₀] (d := 3) (by
        have hle := finrank_range_le_card (R := F) (b := ![E.a l₀])
        rw [Fintype.card_fin] at hle
        change finrank F (Submodule.span F (Set.range ![E.a l₀])) ≤ 1 at hle
        omega)
      obtain ⟨y, hyK, hy⟩ := exists_mem_not_mem_span_singleton (by omega : 2 ≤ finrank F K) x
      apply E.not_all_dyads_vanish (pair_independent_of_not_mem' hx0 hy)
      intro l
      by_cases hl : E.IsSquare l
      · obtain ⟨c, hc'⟩ := E.square_proportional hc n hn hl₀ hl
        obtain ⟨γ, hγ⟩ := hl
        have hy0 : E.a l₀ y = 0 := by simpa using hKa y hyK 0
        rw [hγ, LinearMap.smul_apply, hc', LinearMap.smul_apply, LinearMap.smul_apply, hy0]
        simp
      · rw [hns l hl, zero_mul]
    · push Not at hex
      obtain ⟨y, hy⟩ := exists_not_mem_span_singleton x
      apply E.not_all_dyads_vanish (pair_independent_of_not_mem' hx0 hy)
      intro l
      by_cases hl : E.IsSquare l
      · rw [hex l hl, zero_mul]
      · rw [hns l hl, zero_mul]

/-- Three summand polar forms are linearly independent. -/
theorem exists_three_polars [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) :
    ∃ n : Fin 3 → ι, LinearIndependent F fun k => E.P (n k) := by
  by_contra h3
  by_cases h2 : ∃ n : Fin 2 → ι, LinearIndependent F fun k => E.P (n k)
  · obtain ⟨n, hn⟩ := h2
    exact E.false_of_polar_rank_two hc n hn h3
  · by_cases h1 : ∃ l, ¬ E.IsSquare l
    · obtain ⟨l₀, hl₀⟩ := h1
      exact E.false_of_polar_rank_one hc l₀ hl₀ h2
    · push Not at h1
      exact E.false_of_all_square hc h1

/-- No summand of a nine-term wedge decomposition is square. -/
theorem not_isSquare [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) (l : ι) :
    ¬ E.IsSquare l := by
  intro hl
  obtain ⟨n, hn⟩ := E.exists_three_polars hc
  have := E.square_polar_card_le hc ![l] n (fun k => by fin_cases k; exact hl)
    (by simpa using linearIndependent_single (F := F) (E.factors_ne_zero hc l).1) hn
  omega

/-- Any two factor planes of a nine-term wedge decomposition meet. -/
theorem planes_meet [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) (i j : ι) :
    ¬ LinearIndependent F ![E.a i, E.b i, E.a j, E.b j] := by
  intro hcomp
  obtain ⟨v, hv⟩ := exists_dual_vectors _ hcomp
  have hai (m : Fin 4) : E.a i (v m) = if 0 = m then 1 else 0 := by simpa using hv 0 m
  have hbi (m : Fin 4) : E.b i (v m) = if 1 = m then 1 else 0 := by simpa using hv 1 m
  have haj (m : Fin 4) : E.a j (v m) = if 2 = m then 1 else 0 := by simpa using hv 2 m
  have hbj (m : Fin 4) : E.b j (v m) = if 3 = m then 1 else 0 := by simpa using hv 3 m
  have hij : LinearIndependent F ![E.P i, E.P j] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrFun (congrFun hst (v 0)) (v 1)
    have h2 := congrFun (congrFun hst (v 2)) (v 3)
    simp [P, productPolar, hai, hbi, haj, hbj] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := E.exists_three_polars hc
  have hk : ∃ k, E.P k ∉ Submodule.span F (Set.range ![E.P i, E.P j]) := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span F (Set.range fun m => E.P (n m)) ≤
        Submodule.span F (Set.range ![E.P i, E.P j]) :=
      Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hall _)
    have h1 := finrank_span_eq_card hn
    have h2 := finrank_range_le_card (R := F) (b := ![E.P i, E.P j])
    rw [Fintype.card_fin] at h1 h2
    change finrank F (Submodule.span F (Set.range ![E.P i, E.P j])) ≤ 2 at h2
    have : Module.Finite F (Submodule.span F (Set.range ![E.P i, E.P j])) :=
      Module.Finite.span_of_finite F (Set.finite_range _)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨k, hk⟩ := hk
  have h3 : LinearIndependent F ![E.P k, E.P i, E.P j] := linearIndependent_finCons.mpr ⟨hij, hk⟩
  have hall : ∀ l, E.P l ∈ Submodule.span F (Set.range ![E.P k, E.P i, E.P j]) := by
    intro l
    by_contra hl
    have h4 : LinearIndependent F ![E.P l, E.P k, E.P i, E.P j] :=
      linearIndependent_finCons.mpr ⟨h3, hl⟩
    have := E.square_polar_card_le hc (Fin.elim0) ![l, k, i, j] (fun m => m.elim0)
      linearIndependent_empty_type (by convert h4 using 1; funext m; fin_cases m <;> rfl)
    omega
  have hmixl : ∀ l, ∃ u : F, E.P l (v 0) (v 2) = u * E.P k (v 0) (v 2) ∧
      E.P l (v 0) (v 3) = u * E.P k (v 0) (v 3) ∧ E.P l (v 1) (v 2) = u * E.P k (v 1) (v 2) ∧
      E.P l (v 1) (v 3) = u * E.P k (v 1) (v 3) := by
    intro l
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hall l)
    refine ⟨c 0, ?_⟩
    rw [← hc']
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp [P, productPolar, hai, hbi, haj, hbj]
  by_cases hB : E.P k (v 0) (v 2) = 0 ∧ E.P k (v 0) (v 3) = 0 ∧ E.P k (v 1) (v 2) = 0 ∧
      E.P k (v 1) (v 3) = 0
  · refine E.complementary_mixed_zero hc i j v hv (fun l => ?_) 1 0 (Or.inl one_ne_zero)
      (fun l hl => absurd hl (E.not_isSquare hc l))
    obtain ⟨u, h1, h2, h3, h4⟩ := hmixl l
    rw [h1, h2, h3, h4, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    simp
  · have hB' : E.P k (v 0) (v 2) ≠ 0 ∨ E.P k (v 0) (v 3) ≠ 0 ∨ E.P k (v 1) (v 2) ≠ 0 ∨
        E.P k (v 1) (v 3) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hB hcon
    exact E.complementary_mixed_ne_zero hc i j v hv _ _ _ _ hB' hmixl (E.not_isSquare hc)

end WedgeDecomposition

end OctonionRank
