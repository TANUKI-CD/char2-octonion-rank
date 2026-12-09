import OctonionRank.LowerBound.SpinTermGroups
import OctonionRank.LowerBound.SmoothConicFrame
import OctonionRank.LowerBound.TwoShortConic
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The two short groups and the remaining group in the twelve local terms.
The equivalences enumerate actual decomposition labels. -/
noncomputable def spinGroupContribution {r n : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    {A : Finset (Fin r)} (a : Fin n ≃ A) (x : Vec 8 F) (y : Vec 4 F × Vec 4 F) :
    Vec 4 F × Vec 4 F :=
  ∑ i : Fin n, (dot (d.a (a i).1) x * dot (d.b (a i).1) (e y)) • f.symm (d.c (a i).1)

omit [CharP F 2] [IsAlgClosed F] in
theorem spinGroupContribution_eq_sum {r n : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    {A : Finset (Fin r)} (a : Fin n ≃ A) (x : Vec 8 F) (y : Vec 4 F × Vec 4 F) :
    spinGroupContribution d e f a x y =
      ∑ i ∈ A, (dot (d.a i) x * dot (d.b i) (e y)) • f.symm (d.c i) := by
  unfold spinGroupContribution
  let g (i : Fin r) := (dot (d.a i) x * dot (d.b i) (e y)) • f.symm (d.c i)
  change (∑ i, (fun k : A => g k.1) (a i)) = ∑ i ∈ A, g i
  rw [Equiv.sum_comp a (fun k : A => g k.1), Finset.sum_coe_sort A g]

omit [CharP F 2] [IsAlgClosed F] in
theorem spin_group_resolved_factors {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (x : Vec 8 F) (a : Fin 4 ≃ activeLabels d x)
    (h : ∀ u v, f.symm (zorn x (e (u,v))) = (u,0)) :
    ∃ E : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i : Fin 4, f.symm (d.c (a i).1) = (E (Pi.single i 1),0)) ∧
      ∀ i u v, dot (d.a (a i).1) x * dot (d.b (a i).1) (e (u,v)) = E.symm u i := by
  let b (i : Fin 4) : Dual F (Vec 4 F × Vec 4 F) :=
    dot (d.a (a i).1) x • (dotLinear (d.b (a i).1)).comp e.toLinearMap
  let c (i : Fin 4) := f.symm (d.c (a i).1)
  have hSum (u v : Vec 4 F) : (∑ i, b i (u,v) • c i) = (u,0) := by
    change spinGroupContribution d e f a x (u,v) = _
    rw [spinGroupContribution_eq_sum, ← Finset.sum_coe_sort (activeLabels d x)]
    rw [spin_term_sum_on_active d e f x (u,v) (activeLabels d x) (by rfl)]
    exact h u v
  exact spin_four_terms_resolving_top b c hSum

omit [CharP F 2] [IsAlgClosed F] in
theorem spin_group_resolved_factors_bottom {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (x : Vec 8 F) (a : Fin 4 ≃ activeLabels d x)
    (h : ∀ u v, f.symm (zorn x (e (u,v))) = (0,v)) :
    ∃ E : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i : Fin 4, f.symm (d.c (a i).1) = (0,E (Pi.single i 1))) ∧
      ∀ i u v, dot (d.a (a i).1) x * dot (d.b (a i).1) (e (u,v)) = E.symm v i := by
  let w := LinearEquiv.prodComm F (Vec 4 F) (Vec 4 F)
  have hw (u v : Vec 4 F) : (w.trans f).symm (zorn x ((w.trans e) (u,v))) = (u,0) := by
    change w (f.symm (zorn x (e (v,u)))) = (u,0)
    rw [h]
    rfl
  obtain ⟨E,hE,hB⟩ := spin_group_resolved_factors d (w.trans e) (w.trans f) x a hw
  exact ⟨E,fun i => congrArg w (hE i),fun i u v => hB i v u⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem spin_group_normalize_weight (a b c : F) (ha : a ≠ 0) :
    (b / a) * (a * c) = b * c := by
  rw [← mul_assoc, div_mul_cancel₀ _ ha]

theorem zorn_two_short_actual_bridge
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q)) :
    let P := activeLabels d p
    let Q := activeLabels d q
    let C := (Finset.univ \ E) \ (P ∪ Q)
    ∃ (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
      (U V D : Vec 4 F ≃ₗ[F] Vec 4 F) (a : Fin 4 ≃ P) (b : Fin 4 ≃ Q)
      (α β : Vec 4 F),
      (∀ (s t r : F) (u v : Vec 4 F), zorn (s • p + t • q + r • z) (e (u,v)) = f (s • u + r • v,r • u + t • v)) ∧
      D.toLinearMap = spinBasisScaling U α ∧ D.symm.toLinearMap = spinBasisScaling V β ∧
      (∀ i, α i = dot (d.a (a i).1) z / dot (d.a (a i).1) p) ∧
      (∀ i, β i = dot (d.a (b i).1) z / dot (d.a (b i).1) q) ∧
      (∀ i u v, dot (d.a (a i).1) p * dot (d.b (a i).1) (e (u,v)) = U.symm u i) ∧
      (∀ i u v, dot (d.a (b i).1) q * dot (d.b (b i).1) (e (u,v)) = V.symm v i) ∧
      ∀ u v, (∀ i ∈ C, dot (d.a i) z * dot (d.b i) (e (u,v)) = 0) ↔ v = D u := by
  classical
  dsimp only
  let P := activeLabels d p
  let Q := activeLabels d q
  let L := Finset.univ \ E
  let C := L \ (P ∪ Q)
  let a : Fin 4 ≃ P := (Finset.equivFinOfCardEq hP).symm
  let b : Fin 4 ≃ Q := (Finset.equivFinOfCardEq hQ).symm
  have hPsub : P ⊆ L := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hEzero i he).1⟩
  have hQsub : Q ⊆ L := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hEzero i he).2.1⟩
  have hPQsub : P ∪ Q ⊆ L := Finset.union_subset hPsub hQsub
  have hL : L.card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hC : C.card = 4 := by
    change (L \ (P ∪ Q)).card = 4
    rw [Finset.card_sdiff_of_subset hPQsub,hL,Finset.card_union_of_disjoint hPQ,hP,hQ]
  let c : Fin 4 ≃ C := (Finset.equivFinOfCardEq hC).symm
  obtain ⟨e,f,hSpin⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  have hPspin (u v : Vec 4 F) : f.symm (zorn p (e (u,v))) = (u,0) := by
    have he : zorn p (e (u,v)) = f (u,0) := by simpa using hSpin 1 0 0 u v
    rw [he,f.symm_apply_apply]
  have hQspin (u v : Vec 4 F) : f.symm (zorn q (e (u,v))) = (0,v) := by
    have he : zorn q (e (u,v)) = f (0,v) := by simpa using hSpin 0 1 0 u v
    rw [he,f.symm_apply_apply]
  obtain ⟨U,hUC,hUB⟩ := spin_group_resolved_factors d e f p a hPspin
  obtain ⟨V,hVC,hVB⟩ := spin_group_resolved_factors_bottom d e f q b hQspin
  let α : Vec 4 F := fun i => dot (d.a (a i).1) z / dot (d.a (a i).1) p
  let β : Vec 4 F := fun i => dot (d.a (b i).1) z / dot (d.a (b i).1) q
  have hPc (u v : Vec 4 F) :
      spinGroupContribution d e f a z (u,v) = (spinBasisScaling U α u,0) := by
    unfold spinGroupContribution
    rw [spinBasisScaling_eq_sum]
    apply Prod.ext
    · change (∑ i, (dot (d.a (a i).1) z * dot (d.b (a i).1) (e (u,v))) •
          f.symm (d.c (a i).1)).1 = _
      rw [Prod.fst_sum,Prod.fst]
      apply Finset.sum_congr rfl
      intro i _
      rw [hUC i,Prod.smul_mk,← hUB i u v]
      dsimp only [α, Prod.fst]
      rw [spin_group_normalize_weight _ _ _ ((mem_activeLabels _ _ _).mp (a i).2)]
    · simp [Prod.snd_sum,hUC,Prod.smul_mk]
  have hQc (u v : Vec 4 F) :
      spinGroupContribution d e f b z (u,v) = (0,spinBasisScaling V β v) := by
    unfold spinGroupContribution
    rw [spinBasisScaling_eq_sum]
    apply Prod.ext
    · simp [Prod.fst_sum,hVC,Prod.smul_mk]
    · change (∑ i, (dot (d.a (b i).1) z * dot (d.b (b i).1) (e (u,v))) •
          f.symm (d.c (b i).1)).2 = _
      rw [Prod.snd_sum,Prod.snd]
      apply Finset.sum_congr rfl
      intro i _
      rw [hVC i,Prod.smul_mk,← hVB i u v]
      dsimp only [β, Prod.snd]
      rw [spin_group_normalize_weight _ _ _ ((mem_activeLabels _ _ _).mp (b i).2)]
  let g (i : Fin 4) : Dual F (Vec 4 F × Vec 4 F) :=
    dot (d.a (c i).1) z • (dotLinear (d.b (c i).1)).comp e.toLinearMap
  let k (i : Fin 4) := f.symm (d.c (c i).1)
  have hzSub : activeLabels d z ⊆ L := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hEzero i he).2.2⟩
  have hLC : P ∪ Q ∪ C = L := by
    ext i
    rw [Finset.mem_union]
    change i ∈ P ∪ Q ∨ i ∈ L \ (P ∪ Q) ↔ i ∈ L
    rw [Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hp => hPQsub hp) And.left,
      fun h => by
        by_cases hp : i ∈ P ∪ Q
        · exact Or.inl hp
        · exact Or.inr ⟨h,hp⟩⟩
  have hDis : Disjoint (P ∪ Q) C := by
    exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hSum (u v : Vec 4 F) :
      (spinBasisScaling U α u,spinBasisScaling V β v) + ∑ i, g i (u,v) • k i = (v,u) := by
    have hZ : zorn z (e (u,v)) = f (v,u) := by simpa using hSpin 0 0 1 u v
    have h := spin_term_sum_on_active d e f z (u,v) L hzSub
    rw [hZ,f.symm_apply_apply,Finset.sum_coe_sort L
      (fun i => (dot (d.a i) z * dot (d.b i) (e (u,v))) • f.symm (d.c i)),
      ← hLC,Finset.sum_union hDis,Finset.sum_union hPQ,
      ← spinGroupContribution_eq_sum d e f a, ← spinGroupContribution_eq_sum d e f b,
      ← spinGroupContribution_eq_sum d e f c,hPc,hQc] at h
    change (spinBasisScaling U α u,spinBasisScaling V β v) +
      spinGroupContribution d e f c z (u,v) = (v,u)
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using h
  obtain ⟨D,hD,hInv,hGraph⟩ := spin_bridge_factor_of_term_sum U V α β g k hSum
  refine ⟨e,f,U,V,D,a,b,α,β,hSpin,
    hD,hInv,fun _ => rfl,fun _ => rfl,hUB,hVB,?_⟩
  intro u v
  rw [← hGraph]
  constructor
  · intro h i
    exact h (c i).1 (c i).2
  · intro h i hi
    obtain ⟨j,hj⟩ := c.surjective ⟨i,hi⟩
    have he := h j
    change dot (d.a (c j).1) z * dot (d.b (c j).1) (e (u,v)) = 0 at he
    rwa [hj] at he

theorem zorn_two_short_with_distinct_radical_ratios_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q))
    (hFive : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (hSeparate : Function.Injective (fun i : activeLabels d p =>
      dot (d.a i.1) z / dot (d.a i.1) p)) : False := by
  classical
  let P := activeLabels d p
  let Q := activeLabels d q
  let C := (Finset.univ \ E) \ (P ∪ Q)
  obtain ⟨e,f,U,V,D,a,b,α,β,hSpin,hD,hInv,hα,_,hUB,hVB,hGraph⟩ :=
    zorn_two_short_actual_bridge d p q z hp hq hpq hpz hqz hz E hE hEzero hP hQ hPQ
  have hαinj : Function.Injective α := by
    intro i j he
    exact a.injective (hSeparate ((hα i).symm.trans (he.trans (hα j))))
  obtain ⟨j,hj⟩ := spin_simple_bridge_eigenlines D U V α β hD hInv hαinj
  let u (i : Fin 4) := U (Pi.single i 1)
  let v (i : Fin 4) := D (u i)
  let y (i : Fin 4) := e (u i,v i)
  have hy (i : Fin 4) : y i ≠ 0 := by
    intro he
    have he' := e.injective (he.trans (map_zero e).symm)
    exact (hj i).1 (congrArg Prod.fst he')
  have hv (i : Fin 4) : v i = α i • u i := (hj i).2.1
  have hyq (i : Fin 4) : zornNorm (y i) = 0 := by
    let x := zornConicParameter p q z (some (α i))
    have hx := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 (some (α i))
    have hXY : zorn x (y i) = 0 := by
      change zorn ((α i)^2 • p + q + α i • z) (e (u i,v i)) = 0
      rw [← one_smul F q,hSpin,hv i,smul_smul,pow_two,one_smul,
        ← two_smul F ((α i * α i) • u i),← two_smul F (α i • u i)]
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [hTwo,zero_smul,zero_smul,← Prod.zero_eq_mk,map_zero]
    exact zornNorm_eq_zero_of_mul_eq_zero_right hx.1 hXY
  have hDist (i k : Fin 4) (hik : i ≠ k) (s : F) : y k ≠ s • y i := by
    intro he
    change e (u k,v k) = s • e (u i,v i) at he
    rw [← map_smul] at he
    have hu : u k = s • u i := congrArg Prod.fst (e.injective he)
    change U (Pi.single k 1) = s • U (Pi.single i 1) at hu
    rw [← map_smul,U.injective.eq_iff] at hu
    have he' := congrFun hu k
    simp [hik.symm] at he'
  have hEP : Disjoint E P := Finset.disjoint_left.mpr (fun i hi hiP =>
    (mem_activeLabels _ _ _).mp hiP (hEzero i hi).1)
  have hEQ : Disjoint E Q := Finset.disjoint_left.mpr (fun i hi hiQ =>
    (mem_activeLabels _ _ _).mp hiQ (hEzero i hi).2.1)
  have hSupp (i : Fin 4) : activeVectorLabels d.b (y i) ⊆ E ∪ {(a i).1,(b (j i)).1} := by
    intro k hk
    have hNZ := (mem_activeVectorLabels _ _ _).mp hk
    by_cases he : k ∈ E
    · exact Finset.mem_union_left _ he
    · by_cases hp' : k ∈ P
      · obtain ⟨l,hl⟩ := a.surjective ⟨k,hp'⟩
        have hli : l = i := by
          by_contra hn
          have hz₀ := (hj i).2.2.1 l hn
          have h := hUB l (u i) (v i)
          change U.symm (u i) l = 0 at hz₀
          rw [hz₀,hl] at h
          exact (mul_ne_zero ((mem_activeLabels _ _ _).mp hp') hNZ) h
        have heq : (a i).1 = k := congrArg Subtype.val (hli ▸ hl)
        exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl heq.symm))
      · by_cases hq' : k ∈ Q
        · obtain ⟨l,hl⟩ := b.surjective ⟨k,hq'⟩
          have hli : l = j i := by
            by_contra hn
            have hz₀ := (hj i).2.2.2 l hn
            have h := hVB l (u i) (v i)
            change V.symm (v i) l = 0 at hz₀
            rw [hz₀,hl] at h
            exact (mul_ne_zero ((mem_activeLabels _ _ _).mp hq') hNZ) h
          have heq : (b (j i)).1 = k := congrArg Subtype.val (hli ▸ hl)
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (by simp [heq]))
        · have hC : k ∈ C := by simp [C,he,hp',hq']
          exact False.elim ((mul_ne_zero
            (zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE hEzero k he) hNZ)
            ((hGraph (u i) (v i)).mpr rfl k hC))
  exact zorn_two_short_four_bridge_inputs_impossible d p q hP hQ hPQ E hE hEP hEQ hFive hNoSecond
    y hy hyq hDist (fun i => (a i).1) (fun i => (b (j i)).1) (fun i => (a i).2) (fun i => (b (j i)).2) hSupp

omit [CharP F 2] [IsAlgClosed F] in
theorem card_filter_equiv_label_group {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {A : Finset κ} (e : ι ≃ A) (p : κ → Prop) [DecidablePred p] :
    (A.filter p).card = (Finset.univ.filter fun i => p (e i).1).card := by
  let j : ι ↪ κ := e.toEmbedding.trans (Function.Embedding.subtype _)
  have h : (Finset.univ.filter fun i => p (e i).1).map j = A.filter p := by
    ext k
    constructor
    · intro hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_filter.mpr ⟨(e i).2,(Finset.mem_filter.mp hi).2⟩
    · intro hk
      obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hk
      obtain ⟨i,he⟩ := e.surjective ⟨k,hi⟩
      refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,congrArg Subtype.val he⟩
      rwa [he]
  rw [← h,Finset.card_map]

theorem zorn_two_short_finite_root_counts [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q))
    (a : Fin 4 ≃ activeLabels d p) (b : Fin 4 ≃ activeLabels d q)
    (D U V : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (hD : D.toLinearMap = spinBasisScaling U α) (hInv : D.symm.toLinearMap = spinBasisScaling V β)
    (hα : ∀ i, α i = dot (d.a (a i).1) z / dot (d.a (a i).1) p)
    (hβ : ∀ i, β i = dot (d.a (b i).1) z / dot (d.a (b i).1) q)
    (t : F) (ht : t ≠ 0) :
    (conicZeroLabels d E p q z (some t)).card =
      2 * (Finset.univ.filter fun i => α i = t).card := by
  classical
  let P := activeLabels d p
  let Q := activeLabels d q
  let L := Finset.univ \ E
  let Z := conicZeroLabels d E p q z (some t)
  let x := zornConicParameter p q z (some t)
  let T (i : Fin 18) := dot (d.a i) x = 0
  let P' := P.filter T
  let Q' := Q.filter T
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  have hZ : Z.map j = P' ∪ Q' := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
      have h0 := (mem_conicZeroLabels d E p q z _ k).mp hk
      by_cases hp' : k.1 ∈ P
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp',h0⟩)
      · by_cases hq' : k.1 ∈ Q
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq',h0⟩)
        · have hp0 : dot (d.a k.1) p = 0 := by simpa only [P,mem_activeLabels,not_not] using hp'
          have hq0 : dot (d.a k.1) q = 0 := by simpa only [Q,mem_activeLabels,not_not] using hq'
          have hz0 := zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE
            hEzero k.1 (Finset.mem_sdiff.mp k.2).2
          rw [dot_conic_parameter_some,hp0,hq0,zero_mul,zero_add,zero_add] at h0
          exact False.elim ((mul_ne_zero hz0 ht) h0)
    · intro h
      have hL : i ∈ L := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => ?_⟩
        rcases Finset.mem_union.mp h with hi | hi
        · exact (mem_activeLabels _ _ _).mp (Finset.mem_filter.mp hi).1 (hEzero i he).1
        · exact (mem_activeLabels _ _ _).mp (Finset.mem_filter.mp hi).1 (hEzero i he).2.1
      have hz' : T i := by
        rcases Finset.mem_union.mp h with hi | hi <;> exact (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i,hL⟩,(mem_conicZeroLabels d E p q z _ _).mpr hz',rfl⟩
  have hAP (i : Fin 4) : T (a i).1 ↔ t ^ 2 + α i * t = 0 := by
    have hiP := (mem_activeLabels _ _ _).mp (a i).2
    have hiQ : dot (d.a (a i).1) q = 0 := by
      by_contra hn
      exact Finset.disjoint_left.mp hPQ (a i).2 ((mem_activeLabels _ _ _).mpr hn)
    unfold T x
    rw [dot_conic_parameter_some,hiQ,add_zero, hα]
    have he : dot (d.a (a i).1) p * t ^ 2 + dot (d.a (a i).1) z * t =
        dot (d.a (a i).1) p * (t ^ 2 + dot (d.a (a i).1) z / dot (d.a (a i).1) p * t) := by
      field_simp [hiP]
    rw [he,mul_eq_zero,or_iff_right hiP]
  have hBQ (i : Fin 4) : T (b i).1 ↔ 1 + β i * t = 0 := by
    have hiQ := (mem_activeLabels _ _ _).mp (b i).2
    have hiP : dot (d.a (b i).1) p = 0 := by
      by_contra hn
      exact Finset.disjoint_left.mp hPQ ((mem_activeLabels _ _ _).mpr hn) (b i).2
    unfold T x
    rw [dot_conic_parameter_some,hiP,zero_mul,zero_add,hβ]
    have he : dot (d.a (b i).1) q + dot (d.a (b i).1) z * t =
        dot (d.a (b i).1) q * (1 + dot (d.a (b i).1) z / dot (d.a (b i).1) q * t) := by
      field_simp [hiQ]
    rw [he,mul_eq_zero,or_iff_right hiQ]
  have hP' : P'.card = (Finset.univ.filter fun i => t ^ 2 + α i * t = 0).card := by
    rw [card_filter_equiv_label_group a T]
    congr 1
    ext i
    simp [hAP]
  have hQ' : Q'.card = (Finset.univ.filter fun i => 1 + β i * t = 0).card := by
    rw [card_filter_equiv_label_group b T]
    congr 1
    ext i
    simp [hBQ]
  have hDis : Disjoint P' Q' :=
    hPQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have he : (Finset.univ.filter fun i => t ^ 2 + α i * t = 0) =
      (Finset.univ.filter fun i => α i = t) := by
    ext i
    have hNeg (x : F) : -x = x := by
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      exact (eq_neg_of_add_eq_zero_left (by rw [← two_mul,hTwo,zero_mul])).symm
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,pow_two,← add_mul,mul_eq_zero,
      ht,or_false,add_eq_zero_iff_eq_neg,hNeg,eq_comm]
  change Z.card = _
  rw [← Finset.card_map j,hZ,Finset.card_union_of_disjoint hDis,hP',hQ',
    ← spin_conic_pure_roots D U V α β hD hInv t ht,he,two_mul]

theorem zorn_two_short_without_third_has_quartic
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q))
    (hFive : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hNoFirst : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeLabels d y).card ≠ 5 ∧ (activeLabels d y).card ≠ 6 ∧ (activeLabels d y).card ≠ 7)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (hNoOther : ∀ t : F, t ≠ 0 → (activeLabels d (zornConicParameter p q z (some t))).card ≠ 4) :
    ∃ t : Option F, (conicZeroLabels d E p q z t).card = 4 := by
  classical
  by_contra! hQuartic
  obtain ⟨_,_,U,V,D,a,b,α,β,_,hD,hInv,hα,hβ,_,_,_⟩ :=
    zorn_two_short_actual_bridge d p q z hp hq hpq hpz hqz hz E hE hEzero hP hQ hPQ
  have hαinj : Function.Injective α := by
    intro i j he
    by_contra hn
    let t := α i
    have ht : t ≠ 0 := by
      have hOutside : (a i).1 ∉ E := fun hi =>
        (mem_activeLabels d p _).mp (a i).2 (hEzero _ hi).1
      have hz0 := zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE
        hEzero (a i).1 hOutside
      change α i ≠ 0
      rw [hα]
      exact div_ne_zero hz0 ((mem_activeLabels d p _).mp (a i).2)
    let A := Finset.univ.filter fun k => α k = t
    let Z := conicZeroLabels d E p q z (some t)
    have hCard : 2 ≤ A.card := by
      have hIn : ({i,j} : Finset (Fin 4)) ⊆ A := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [A,t]
        · rw [Finset.mem_singleton.mp hk]
          simp [A,t,he.symm]
      have hc := Finset.card_le_card hIn
      simpa [Finset.card_insert_of_notMem (show i ∉ ({j} : Finset (Fin 4)) by simpa using hn)] using hc
    have hCounts : Z.card = 2 * A.card :=
      zorn_two_short_finite_root_counts d p q z hp hq hpq hpz hqz hz E hE hEzero hPQ
        a b D U V α β hD hInv hα hβ t ht
    have hPos : Z.Nonempty := Finset.card_pos.mp (by omega)
    have hDeg := zorn_conic_root_degrees d p q z hp hq hpq hpz hqz hz E hE hEzero hNoFirst (some t) hPos
    change Z.card = 2 ∨ Z.card = 3 ∨ Z.card = 4 ∨ Z.card = 8 at hDeg
    have hX := conic_active_count_eq d E p q z hEzero (some t)
    rw [hE] at hX
    change (activeLabels d (zornConicParameter p q z (some t))).card = 12 - Z.card at hX
    have hNon4 : Z.card ≠ 4 := hQuartic (some t)
    have hNon8 : Z.card ≠ 8 := by
      intro h
      rw [h] at hX
      exact hNoOther t ht hX
    omega
  have hSeparate : Function.Injective (fun i : activeLabels d p =>
      dot (d.a i.1) z / dot (d.a i.1) p) := by
    intro i j h
    obtain ⟨u,rfl⟩ := a.surjective i
    obtain ⟨v,rfl⟩ := a.surjective j
    exact congrArg a (hαinj ((hα u).trans (h.trans (hα v).symm)))
  exact zorn_two_short_with_distinct_radical_ratios_impossible d p q z hp hq hpq hpz hqz hz
    E hE hEzero hP hQ hPQ hFive hNoSecond hSeparate

end OctonionRank
