import OctonionRank.LowerBound.FiveCircuitAssembly

/-! Residue cancellation for a class of proportional inactive labels.

Abstractly: two subspaces `Bs, Cs` of `ι → F` with `dim Bs + dim Cs ≥ |ι|` that are orthogonal
for the weighted pairing `Σ κ_t b_t c_t` force `Σ κ_t⁻¹ f_t g_t = 0` whenever `g ⊥ Bs` and
`f ⊥ Cs`. For Zorn slices this gives the cancellation of the pole contributed by the labels
vanishing on a totally singular pencil `⟨x₀, p⟩`, which is the hypothesis of the cleared
radical Schur count of the four-circuit modules. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate dot product as a bilinear form. -/
def coordDotForm : LinearMap.BilinForm F (ι → F) :=
  LinearMap.mk₂ F (fun v w => ∑ t, v t * w t)
    (fun v v' w => by simp [add_mul, Finset.sum_add_distrib])
    (fun c v w => by simp [Finset.mul_sum, mul_assoc])
    (fun v w w' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c v w => by simp [Finset.mul_sum, mul_left_comm])

theorem coordDotForm_apply (v w : ι → F) : coordDotForm v w = ∑ t, v t * w t := rfl

theorem coordDotForm_nondegenerate : (coordDotForm (F := F) (ι := ι)).Nondegenerate := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · funext s
    have := hv (Pi.single s 1)
    simpa [coordDotForm_apply, Pi.single_apply] using this
  · funext s
    have := hw (Pi.single s 1)
    simpa [coordDotForm_apply, Pi.single_apply] using this

/-- **Weighted pairing residue.** -/
theorem weighted_pairing_residue {Y Z : Type*} [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    (κ : ι → F) (hκ : ∀ t, κ t ≠ 0) (β : Y →ₗ[F] (ι → F)) (γ : Z →ₗ[F] (ι → F))
    (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (hdim : Fintype.card ι ≤ finrank F Y + finrank F Z)
    (hBC : ∀ y z, ∑ t, κ t * β y t * γ z t = 0)
    (g f : ι → F) (hg : ∀ y, ∑ t, g t * β y t = 0) (hf : ∀ z, ∑ t, f t * γ z t = 0) :
    ∑ t, (κ t)⁻¹ * f t * g t = 0 := by
  set Cs := LinearMap.range γ
  set V := LinearMap.range (termDiagonal κ ∘ₗ β)
  have hVle : V ≤ coordDotForm.orthogonal Cs := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨z, rfl⟩
    change ∑ t, γ z t * (κ t * β y t) = 0
    rw [← hBC y z]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hinj : Function.Injective (termDiagonal κ ∘ₗ β) := by
    intro y y' h
    apply hβ
    funext t
    have := congrFun h t
    change κ t * β y t = κ t * β y' t at this
    exact mul_left_cancel₀ (hκ t) this
  have hVdim : finrank F V = finrank F Y := LinearMap.finrank_range_of_inj hinj
  have hCdim : finrank F Cs = finrank F Z := LinearMap.finrank_range_of_inj hγ
  have hOrth := LinearMap.BilinForm.finrank_orthogonal coordDotForm_nondegenerate Cs
  rw [Module.finrank_fintype_fun_eq_card] at hOrth
  have hEq : V = coordDotForm.orthogonal Cs := Submodule.eq_of_le_of_finrank_le hVle (by omega)
  have hfV : f ∈ V := by
    rw [hEq, LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨z, rfl⟩
    change ∑ t, γ z t * f t = 0
    rw [← hf z]
    exact Finset.sum_congr rfl fun t _ => by ring
  obtain ⟨y, hy⟩ := hfV
  have hft : ∀ t, f t = κ t * β y t := fun t => (congrFun hy t).symm
  rw [← hg y]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hft t, ← mul_assoc, inv_mul_cancel₀ (hκ t), one_mul, mul_comm]

end Abstract

/-- **Class residue cancellation** for twelve local labels. The labels of `L` vanishing on the
totally singular pencil `⟨x₀, p⟩` have weighted residue zero in every intrinsic Gale pairing,
the weights being their values at `q`. -/
theorem zorn_class_residue [Infinite F] [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 12)
    (hBL : labelKernel d.b L = ⊥) (hCL : labelKernel d.c L = ⊥)
    (x₀ p q : Vec 8 F) (hx₀ : x₀ ≠ 0) (hsep : ∀ s : F, p ≠ s • x₀)
    (hx₀0 : zornNorm x₀ = 0) (hp0 : zornNorm p = 0) (hxp : zornPolar x₀ p = 0)
    (hOut : ∀ i ∉ L, dot (d.a i) x₀ = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (hκ : ∀ i ∈ L, dot (d.a i) x₀ = 0 → dot (d.a i) p = 0 → dot (d.a i) q ≠ 0)
    (g : (conicTermInput d L).range.dualAnnihilator) (f : (conicTermOutput d L).ker) :
    ∑ i ∈ Finset.univ.filter (fun i : L => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0),
      (dot (d.a i.1) q)⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0 := by
  classical
  set A := Finset.univ.filter (fun i : L => dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0)
  set SA := L.filter (fun t => ¬ (dot (d.a t) x₀ = 0 ∧ dot (d.a t) p = 0))
  set Y := labelKernel d.b SA
  set Z := labelKernel d.c SA
  have hmemA : ∀ i : L, i ∈ A ↔ dot (d.a i.1) x₀ = 0 ∧ dot (d.a i.1) p = 0 := fun i => by
    simp [A]
  have hmemSA : ∀ t, t ∈ SA ↔ t ∈ L ∧ ¬ (dot (d.a t) x₀ = 0 ∧ dot (d.a t) p = 0) := fun t => by
    simp [SA]
  -- the maps to the class coordinates
  let β : Y →ₗ[F] (A → F) := LinearMap.pi fun i => (dotLinear (d.b i.1.1)).comp Y.subtype
  let γ : Z →ₗ[F] (A → F) := LinearMap.pi fun i => (dotLinear (d.c i.1.1)).comp Z.subtype
  have hβ : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hyL : (y : Vec 8 F) ∈ labelKernel d.b L := by
      rw [mem_labelKernel]
      intro t ht
      by_cases hA : (⟨t, ht⟩ : L) ∈ A
      · exact congrFun hy ⟨⟨t, ht⟩, hA⟩
      · exact (mem_labelKernel _ _ _).mp y.2 t ((hmemSA t).mpr ⟨ht, (hmemA ⟨t, ht⟩).not.mp hA⟩)
    rw [hBL] at hyL
    exact Subtype.ext hyL
  have hγ : Function.Injective γ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hzL : (z : Vec 8 F) ∈ labelKernel d.c L := by
      rw [mem_labelKernel]
      intro t ht
      by_cases hA : (⟨t, ht⟩ : L) ∈ A
      · exact congrFun hz ⟨⟨t, ht⟩, hA⟩
      · exact (mem_labelKernel _ _ _).mp z.2 t ((hmemSA t).mpr ⟨ht, (hmemA ⟨t, ht⟩).not.mp hA⟩)
    rw [hCL] at hzL
    exact Subtype.ext hzL
  -- the pencil and its generic point
  set P := Submodule.span F ({x₀, p} : Set (Vec 8 F))
  have hP2 : finrank F P = 2 := by
    have hInd : LinearIndependent F ![x₀, p] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.mp hab).resolve_right hx₀, rfl⟩
      · exfalso
        apply hsep (-(a / b))
        have : b • p = -(a • x₀) := eq_neg_of_add_eq_zero_right hab
        calc p = b⁻¹ • (b • p) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = -(a / b) • x₀ := by rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    have hr : Set.range ![x₀, p] = ({x₀, p} : Set (Vec 8 F)) := by
      ext v; simp [eq_comm]; tauto
    show finrank F (Submodule.span F ({x₀, p} : Set (Vec 8 F))) = 2
    rw [← hr, finrank_span_eq_card hInd, Fintype.card_fin]
  have hdotP : ∀ t, ∀ w ∈ P, dot (d.a t) x₀ = 0 → dot (d.a t) p = 0 → dot (d.a t) w = 0 := by
    intro t w hw h1 h2
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, h1, h2]
    ring
  have hSupp : subspaceSupport d.a P = SA := by
    ext t
    rw [mem_subspaceSupport, hmemSA]
    constructor
    · rintro ⟨w, hw, hne⟩
      have htL : t ∈ L := by
        by_contra htL
        exact hne (hdotP t w hw (hOut t htL).1 (hOut t htL).2.1)
      exact ⟨htL, fun h => hne (hdotP t w hw h.1 h.2)⟩
    · rintro ⟨_, h⟩
      by_cases h1 : dot (d.a t) x₀ = 0
      · exact ⟨p, Submodule.subset_span (by simp), fun h2 => h ⟨h1, h2⟩⟩
      · exact ⟨x₀, Submodule.subset_span (by simp), h1⟩
  obtain ⟨x', hx'P, hx'A⟩ := exists_pencil_input_realizing_support d.a P hP2
  have hSA8 : 8 ≤ SA.card := by
    rw [← hSupp]; exact zorn_two_subspace_support_lower d P hP2.ge
  have hx'0 : zornNorm x' = 0 := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx'P
    rw [zornNorm_add, zornNorm_smul, zornNorm_smul, hx₀0, hp0, zornPolar_smul_left,
      zornPolar_smul_right, hxp]
    ring
  have hact : activeLabels d x' = SA := by
    rw [← hSupp, ← hx'A]; rfl
  have hx'ne : x' ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ : SA.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hact, h] at ht
    exact (mem_activeLabels _ _ _).mp ht (by simp [dot])
  have hSyl := firstSlice_active_rank_lower d x'
  rw [firstSlice_zorn_rank_at_null hx'ne hx'0, outputColumns_rank, inputRows_rank, hact] at hSyl
  have hYd := labelKernel_finrank d.b SA
  have hZd := labelKernel_finrank d.c SA
  have hcardA : A.card + SA.card = 12 := by
    have h1 : (A.map (Function.Embedding.subtype (· ∈ L))) = L.filter
        (fun t => dot (d.a t) x₀ = 0 ∧ dot (d.a t) p = 0) := by
      ext t
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, (hmemA i).mp hi⟩
      · rintro ⟨ht, h⟩; exact ⟨⟨t, ht⟩, (hmemA ⟨t, ht⟩).mpr h, rfl⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := L)
      (fun t => dot (d.a t) x₀ = 0 ∧ dot (d.a t) p = 0)
    rw [← h1, Finset.card_map, hL] at h2
    exact h2
  have hdim : Fintype.card A ≤ finrank F Y + finrank F Z := by
    rw [Fintype.card_coe]
    change finrank F Y + _ = 8 at hYd
    change finrank F Z + _ = 8 at hZd
    omega
  -- sums over the class
  have hsumA : ∀ h : L → F, (∀ i : L, i ∉ A → h i = 0) → ∑ i : L, h i = ∑ i : A, h i.1 := by
    intro h hh
    rw [Finset.sum_coe_sort A h]
    exact (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hh i hi).symm
  have hsumL : ∀ h : Fin 18 → F, (∀ t ∉ L, h t = 0) → ∑ t, h t = ∑ i : L, h i.1 := by
    intro h hh
    rw [Finset.sum_coe_sort L h]
    exact (Finset.sum_subset (Finset.subset_univ L) fun t _ ht => hh t ht).symm
  have hBC : ∀ (y : Y) (z : Z), ∑ i : A, dot (d.a i.1.1) q * β y i * γ z i = 0 := by
    intro y z
    have hK : ∀ w ∈ ({x₀, p} : Set (Vec 8 F)), activeLabels d w ⊆ SA := by
      intro w hw t ht
      rw [← hSupp]
      exact (mem_subspaceSupport _ _ _).mpr ⟨w, Submodule.subset_span hw,
        (mem_activeLabels _ _ _).mp ht⟩
    have hc := zorn_pencil_opposing_kernels_contract_zero d x₀ p hx₀ hsep hx₀0 hp0 hxp SA
      (hK x₀ (by simp)) (hK p (by simp)) q y z y.2 z.2
    rw [zorn_evaluated_term_sum d, fiveCircuit_dot_sum_left] at hc
    rw [hsumL _ (fun t ht => by rw [(hOut t ht).2.2, zero_mul, zero_mul])] at hc
    rw [hsumA _ (fun i hi => by
      have : (i.1 : Fin 18) ∈ SA := (hmemSA i.1).mpr ⟨i.2, (hmemA i).not.mp hi⟩
      rw [(mem_labelKernel _ _ _).mp y.2 i.1 this, mul_zero, zero_mul])] at hc
    rw [← hc]
    rfl
  have hg : ∀ y : Y, ∑ i : A, g.1 (Pi.single i.1 1) * β y i = 0 := by
    intro y
    have h0 : g.1 (conicTermInput d L y) = 0 :=
      (Submodule.mem_dualAnnihilator g.1).mp g.2 _ ⟨y, rfl⟩
    have hexp : conicTermInput d L y = ∑ i : L, dot (d.b i.1) y • Pi.single i (1 : F) := by
      funext m
      simp [conicTermInput, Finset.sum_apply, Pi.single_apply]
      rfl
    rw [hexp, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    rw [hsumA _ (fun i hi => by
      have : (i.1 : Fin 18) ∈ SA := (hmemSA i.1).mpr ⟨i.2, (hmemA i).not.mp hi⟩
      rw [(mem_labelKernel _ _ _).mp y.2 i.1 this, zero_mul])] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hf : ∀ z : Z, ∑ i : A, f.1 i.1 * γ z i = 0 := by
    intro z
    have h0 := congrArg (fun v => dot v z) (LinearMap.mem_ker.mp f.2)
    simp only [conicTermOutput_apply, fiveCircuit_dot_sum_left] at h0
    rw [show dot (0 : Vec 8 F) z = 0 by simp [dot]] at h0
    rw [hsumA _ (fun i hi => by
      have : (i.1 : Fin 18) ∈ SA := (hmemSA i.1).mpr ⟨i.2, (hmemA i).not.mp hi⟩
      rw [(mem_labelKernel _ _ _).mp z.2 i.1 this, mul_zero])] at h0
    rw [← h0]
    rfl
  have hres := weighted_pairing_residue (fun i : A => dot (d.a i.1.1) q)
    (fun i => hκ i.1.1 i.1.2 ((hmemA i.1).mp i.2).1 ((hmemA i.1).mp i.2).2) β γ hβ hγ hdim hBC
    (fun i => g.1 (Pi.single i.1 1)) (fun i => f.1 i.1) hg hf
  rw [← hres, ← Finset.sum_coe_sort A]

end OctonionRank
