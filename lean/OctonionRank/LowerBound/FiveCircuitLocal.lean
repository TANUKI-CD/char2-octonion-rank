import OctonionRank.LowerBound.FiveCircuitModes

/-! Translations between label-level statements and the local coefficient maps
`conicTermInput d L`, `conicTermOutput d L`, together with the totally singular three-spaces
`R ⊕ ⟨u⟩` of a polar-rank-two four-space. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

theorem fiveCircuit_dot_comm {n : ℕ} (a x : Vec n F) : dot a x = dot x a := by
  simp only [dot, mul_comm]

theorem fiveCircuit_dot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (u : ι → F)
    (c : ι → Vec n F) (z : Vec n F) :
    dot (∑ i ∈ s, u i • c i) z = ∑ i ∈ s, u i * dot (c i) z := by
  rw [fiveCircuit_dot_comm]
  change dotLinear z (∑ i ∈ s, u i • c i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  congr 1
  exact fiveCircuit_dot_comm _ _

/-- The kernel of the local input map is the common kernel of the local second factors. -/
theorem conicTermInput_ker (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) : LinearMap.ker (conicTermInput d L) = labelKernel d.b L := by
  ext y
  rw [LinearMap.mem_ker, mem_labelKernel]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i.1 i.2

/-- An opposing input supported on one label gives a coordinate vector in the input image. -/
theorem conicTermInput_single_of_sparse (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (e : L) (y : Vec 8 F)
    (hy : ∀ t ∈ L, t ≠ e.1 → dot (d.b t) y = 0) (he : dot (d.b e.1) y = 1) :
    conicTermInput d L y = Pi.single e 1 := by
  funext i
  change dot (d.b i.1) y = _
  by_cases h : i = e
  · subst h; rw [he]; simp
  · rw [hy i.1 i.2 (fun h' => h (Subtype.ext h')), Pi.single_eq_of_ne h]

/-- An output covector supported on one label kills that coordinate on every column relation. -/
theorem conicTermOutput_ker_coord_of_sparse (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (e : L) (z : Vec 8 F)
    (hz : ∀ t ∈ L, t ≠ e.1 → dot (d.c t) z = 0) (he : dot (d.c e.1) z = 1) :
    ∀ u ∈ LinearMap.ker (conicTermOutput d L), u e = 0 := by
  intro u hu
  have h := congrArg (fun v => dot v z) (LinearMap.mem_ker.mp hu)
  simp only [conicTermOutput_apply] at h
  rw [fiveCircuit_dot_sum_left] at h
  have hz0 : dot (0 : Vec 8 F) z = 0 := by simp [dot]
  rw [hz0, Finset.sum_eq_single e] at h
  · rwa [he, mul_one] at h
  · intro i _ hi
    rw [hz i.1 i.2 (fun h' => hi (Subtype.ext h')), mul_zero]
  · intro h'; exact absurd (Finset.mem_univ e) h'

/-- The active output columns span when their common output annihilator is zero. -/
theorem local_active_columns_surjective [DecidableEq F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x : Vec 8 F)
    (hK : labelKernel d.c (L.filter fun t => dot (d.a t) x ≠ 0) = ⊥) :
    Function.Surjective
      (conicTermOutput d L ∘ₗ termDiagonal (fun i : L => dot (d.a i.1) x)) := by
  classical
  set K := L.filter fun t => dot (d.a t) x ≠ 0
  have hSpan : labelSpan (F := F) d.c K = ⊤ := by
    have h := labelKernel_finrank d.c K
    rw [hK, finrank_bot, zero_add] at h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨htL, hta⟩ := Finset.mem_filter.mp ht
  refine ⟨Pi.single ⟨t, htL⟩ (dot (d.a t) x)⁻¹, ?_⟩
  change conicTermOutput d L (termDiagonal _ (Pi.single ⟨t, htL⟩ (dot (d.a t) x)⁻¹)) = d.c t
  have hD : termDiagonal (fun i : L => dot (d.a i.1) x) (Pi.single ⟨t, htL⟩ (dot (d.a t) x)⁻¹) =
      Pi.single ⟨t, htL⟩ 1 := by
    funext i
    change dot (d.a i.1) x * (Pi.single (⟨t, htL⟩ : L) (dot (d.a t) x)⁻¹ : L → F) i = _
    by_cases h : i = ⟨t, htL⟩
    · subst h; simp [mul_inv_cancel₀ hta]
    · simp [Pi.single_eq_of_ne h]
  rw [hD]
  exact output_term_column_at_single d L ⟨t, htL⟩

/-- The active second factors are injective when their common kernel is zero. -/
theorem local_active_inputs_injective [DecidableEq F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x : Vec 8 F)
    (hK : labelKernel d.b (L.filter fun t => dot (d.a t) x ≠ 0) = ⊥) :
    Function.Injective
      (termDiagonal (fun i : L => dot (d.a i.1) x) ∘ₗ conicTermInput d L) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← hK]
  intro y hy
  rw [mem_labelKernel]
  intro t ht
  obtain ⟨htL, hta⟩ := Finset.mem_filter.mp ht
  have h := congrFun (LinearMap.mem_ker.mp hy) ⟨t, htL⟩
  change dot (d.a t) x * dot (d.b t) y = 0 at h
  exact (mul_eq_zero.mp h).resolve_left hta

/-- With all local labels active, the local output map composed with the weights is onto. -/
theorem local_all_active_surjective (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (x : Vec 8 F) (hC : Function.Surjective (conicTermOutput d L))
    (hAll : ∀ i : L, dot (d.a i.1) x ≠ 0) :
    Function.Surjective
      (conicTermOutput d L ∘ₗ termDiagonal (fun i : L => dot (d.a i.1) x)) := by
  intro z
  obtain ⟨t, ht⟩ := hC z
  refine ⟨fun i => (dot (d.a i.1) x)⁻¹ * t i, ?_⟩
  change conicTermOutput d L (termDiagonal _ _) = z
  have : termDiagonal (fun i : L => dot (d.a i.1) x) (fun i => (dot (d.a i.1) x)⁻¹ * t i) = t := by
    funext i
    change dot (d.a i.1) x * ((dot (d.a i.1) x)⁻¹ * t i) = t i
    rw [← mul_assoc, mul_inv_cancel₀ (hAll i), one_mul]
  rw [this, ht]

/-- The product with a vector supported on the local labels. -/
theorem zorn_local_term_sum (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (w y : Vec 8 F) (hw : ∀ i ∉ L, dot (d.a i) w = 0) :
    zorn w y = ∑ i ∈ L, (dot (d.a i) w * dot (d.b i) y) • d.c i := by
  rw [zorn_evaluated_term_sum d, ← Finset.sum_subset (Finset.subset_univ L)]
  intro i _ hi
  rw [hw i hi, zero_mul, zero_smul]

/-- The polar-orthogonal of one vector of a subspace. -/
def polarOrthogonalIn (W : Submodule F (Vec 8 F)) (u : Vec 8 F) : Submodule F (Vec 8 F) :=
  W ⊓ LinearMap.ker (zornPolarForm u)

theorem mem_polarOrthogonalIn (W : Submodule F (Vec 8 F)) (u x : Vec 8 F) :
    x ∈ polarOrthogonalIn W u ↔ x ∈ W ∧ zornPolar u x = 0 := Iff.rfl

theorem polarOrthogonalIn_finrank (W : Submodule F (Vec 8 F)) {u v : Vec 8 F}
    (hv : v ∈ W) (huv : zornPolar u v = 1) :
    finrank F (polarOrthogonalIn W u) + 1 = finrank F W := by
  let f := (zornPolarForm u).domRestrict W
  have hf : Function.Surjective f := by
    intro c
    refine ⟨c • ⟨v, hv⟩, ?_⟩
    change zornPolar u (c • v) = c
    rw [zornPolar_smul_right, huv, mul_one]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at h
  have hk : finrank F (LinearMap.ker f) = finrank F (polarOrthogonalIn W u) := by
    have : LinearMap.ker f = (polarOrthogonalIn W u).comap W.subtype := by
      ext x
      simp [f, polarOrthogonalIn, LinearMap.mem_ker]
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  omega

end OctonionRank
