import OctonionRank.LowerBound.EightLabelPencils
import OctonionRank.LowerBound.SmoothPencilErasure
import OctonionRank.LowerBound.SpinFrame

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

private theorem spin_product_mem_short_image
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p z y : Vec 8 F) (hp : p ≠ 0) (hpq : zornNorm p = 0) (hP : (activeLabels d p).card = 4)
    (h : ∀ i, i ∉ activeLabels d p → dot (d.a i) z * dot (d.b i) y = 0) :
    zorn z y ∈ (zornLeft p).range := by
  classical
  rw [← eval_zornTensor, d.eval_eq]
  have he : (fun o => ∑ i, dot (d.a i) z * dot (d.b i) y * d.c i o) =
      ∑ i, (dot (d.a i) z * dot (d.b i) y) • d.c i := by
    funext o
    simp [Finset.sum_apply]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ activeLabels d p
  · obtain ⟨t, ht⟩ := zorn_first_short_outputs_in_range d hp hpq hP i hi
    exact (zornLeft p).range.smul_mem _ ⟨t, ht⟩
  · rw [h i hi, zero_smul]
    exact (zornLeft p).range.zero_mem

theorem spin_bridge_support_hits_both_shorts
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (C : Finset (Fin 18)) (hA : (activeLabels d p).card = 4) (hB : (activeLabels d q).card = 4)
    (hSupport : activeLabels d z ⊆ activeLabels d p ∪ activeLabels d q ∪ C)
    (y : Vec 8 F) (hy : y ≠ 0) (hC : ∀ i ∈ C, dot (d.b i) y = 0) :
    (∃ i ∈ activeLabels d p, dot (d.b i) y ≠ 0) ∧
      (∃ i ∈ activeLabels d q, dot (d.b i) y ≠ 0) := by
  classical
  have hp0 : p ≠ 0 := by
    intro h
    simp [h, zornPolar] at hpq
  have hq0 : q ≠ 0 := by
    intro h
    simp [h, zornPolar] at hpq
  obtain ⟨e,f,hSpin⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  obtain ⟨⟨u,v⟩, huv⟩ := e.surjective y
  have hPmul (a b : Vec 4 F) : zorn p (e (a,b)) = f (a,0) := by
    simpa using hSpin 1 0 0 a b
  have hQmul (a b : Vec 4 F) : zorn q (e (a,b)) = f (0,b) := by
    simpa using hSpin 0 1 0 a b
  have hZmul : zorn z (e (u,v)) = f (v,u) := by simpa using hSpin 0 0 1 u v
  have hKill (a : Vec 8 F) (h : ∀ i ∈ activeLabels d a, dot (d.b i) y = 0) :
      zorn a y = 0 := by
    rw [← eval_zornTensor, d.eval_eq]
    funext o
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ activeLabels d a
    · rw [h i hi, mul_zero, zero_mul]
    · have hzero : dot (d.a i) a = 0 := by simpa only [mem_activeLabels, not_not] using hi
      rw [hzero, zero_mul, zero_mul]
  have hOther (i : Fin 18) (hiA : i ∉ activeLabels d p)
      (hiB : i ∉ activeLabels d q) (hiC : i ∉ C) : dot (d.a i) z = 0 := by
    by_contra! hn
    have hIn := hSupport ((mem_activeLabels _ _ _).mpr hn)
    simp [hiA, hiB, hiC] at hIn
  constructor
  · by_contra! h
    have he := hKill p h
    rw [← huv, hPmul, ← map_zero f] at he
    have hu0 : u = 0 := congrArg Prod.fst (f.injective he)
    have hzq := spin_product_mem_short_image d q z y hq0 hq hB (by
      intro i hi
      by_cases hiA : i ∈ activeLabels d p
      · rw [h i hiA, mul_zero]
      by_cases hiC : i ∈ C
      · rw [hC i hiC, mul_zero]
      rw [hOther i hiA hi hiC, zero_mul])
    obtain ⟨t, ht⟩ := hzq
    obtain ⟨⟨a,b⟩, hab⟩ := e.surjective t
    change zorn q t = zorn z y at ht
    rw [← hab, ← huv, hQmul, hZmul] at ht
    have hv0 : v = 0 := (congrArg Prod.fst (f.injective ht)).symm
    exact hy (huv.symm.trans (by rw [hu0, hv0]; exact map_zero e))
  · by_contra! h
    have he := hKill q h
    rw [← huv, hQmul, ← map_zero f] at he
    have hv0 : v = 0 := congrArg Prod.snd (f.injective he)
    have hzp := spin_product_mem_short_image d p z y hp0 hp hA (by
      intro i hi
      by_cases hiB : i ∈ activeLabels d q
      · rw [h i hiB, mul_zero]
      by_cases hiC : i ∈ C
      · rw [hC i hiC, mul_zero]
      rw [hOther i hi hiB hiC, zero_mul])
    obtain ⟨t, ht⟩ := hzp
    obtain ⟨⟨a,b⟩, hab⟩ := e.surjective t
    change zorn p t = zorn z y at ht
    rw [← hab, ← huv, hPmul, hZmul] at ht
    have hu0 : u = 0 := (congrArg Prod.snd (f.injective ht)).symm
    exact hy (huv.symm.trans (by rw [hu0, hv0]; exact map_zero e))

theorem rank_seven_of_five_circuit_labels_and_two_short_labels
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q : Vec 8 F) (E U : Finset (Fin 18))
    (hEp : Disjoint E (activeLabels d p)) (hEq : Disjoint E (activeLabels d q))
    (hPQ : Disjoint (activeLabels d p) (activeLabels d q))
    (hFive : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hEU : 5 ≤ (U ∩ E).card)
    (i j : Fin 18) (hi : i ∈ U ∩ activeLabels d p) (hj : j ∈ U ∩ activeLabels d q) :
    7 ≤ finrank F (labelSpan (F := F) d.a U) := by
  classical
  obtain ⟨I,hI,hI5⟩ := Finset.exists_subset_card_eq hEU
  let V := labelSpan (F := F) d.a I
  let P := Submodule.span F {d.a i}
  let Q := Submodule.span F {d.a j}
  have hVan (a : Vec 8 F) (h : Disjoint E (activeLabels d a)) : V ≤ (dotLinear a).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    have he := (Finset.mem_inter.mp (hI hk)).2
    have hn := Finset.disjoint_left.mp h he
    have hz : dot (d.a k) a = 0 := by simpa only [mem_activeLabels, not_not] using hn
    change dot a (d.a k) = 0
    simpa only [dot, mul_comm] using hz
  have hiP := (mem_activeLabels _ _ _).mp (Finset.mem_inter.mp hi).2
  have hjQ := (mem_activeLabels _ _ _).mp (Finset.mem_inter.mp hj).2
  have hiQ : dot (d.a i) q = 0 := by
    have h := Finset.disjoint_left.mp hPQ (Finset.mem_inter.mp hi).2
    simpa only [mem_activeLabels, not_not] using h
  have hnI : d.a i ∉ V := by
    intro h
    have he : dot p (d.a i) = 0 := hVan p hEp h
    apply hiP
    simpa only [dot, mul_comm] using he
  have hVQ : V ⊔ P ≤ (dotLinear q).ker := by
    apply sup_le (hVan q hEq)
    apply Submodule.span_le.mpr
    rintro w ⟨rfl⟩
    change dot q (d.a i) = 0
    simpa only [dot, mul_comm] using hiQ
  have hnJ : d.a j ∉ V ⊔ P := by
    intro h
    have he : dot q (d.a j) = 0 := hVQ h
    apply hjQ
    simpa only [dot, mul_comm] using he
  have hdimV : finrank F V = 5 := hFive I hI5
  have hdimVP : finrank F ↥(V ⊔ P) = 6 := by
    change finrank F ↥(V ⊔ Submodule.span F {d.a i}) = 6
    rw [Submodule.finrank_sup_span_singleton hnI, hdimV]
  have hdim : finrank F ↥((V ⊔ P) ⊔ Q) = 7 := by
    change finrank F ↥((V ⊔ P) ⊔ Submodule.span F {d.a j}) = 7
    rw [Submodule.finrank_sup_span_singleton hnJ, hdimVP]
  have hIncl : (V ⊔ P) ⊔ Q ≤ labelSpan (F := F) d.a U := by
    apply sup_le
    · apply sup_le
      · exact labelSpan_mono d.a (hI.trans Finset.inter_subset_left)
      · apply Submodule.span_le.mpr
        rintro w ⟨rfl⟩
        exact Submodule.subset_span ⟨i, (Finset.mem_inter.mp hi).1, rfl⟩
    · apply Submodule.span_le.mpr
      rintro w ⟨rfl⟩
      exact Submodule.subset_span ⟨j, (Finset.mem_inter.mp hj).1, rfl⟩
  exact hdim ▸ Submodule.finrank_mono hIncl

theorem zorn_smooth_six_support_contradiction
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z x : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) (hx0 : x ≠ 0) (hxq : zornNorm x = 0)
    (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hX : (activeLabels d x).card = 8)
    (E C : Finset (Fin 18)) (hE : E.card = 6)
    (hPartition : Finset.univ \ E = activeLabels d p ∪ activeLabels d q ∪ C)
    (hEinactive : Disjoint E (activeLabels d x)) (hBridge : C ⊆ activeLabels d x)
    (hZsupport : activeLabels d z ⊆ activeLabels d p ∪ activeLabels d q ∪ C)
    (hFiveFirst : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hFiveThird : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (hNoFirst : ∀ a : Vec 8 F, a ≠ 0 → zornNorm a = 0 →
      (activeLabels d a).card ≠ 5 ∧ (activeLabels d a).card ≠ 6 ∧
        (activeLabels d a).card ≠ 7)
    (hNoSecond : ∀ b : Vec 8 F, b ≠ 0 → zornNorm b = 0 →
      (activeVectorLabels d.b b).card ≠ 5 ∧ (activeVectorLabels d.b b).card ≠ 6 ∧
        (activeVectorLabels d.b b).card ≠ 7)
    (hNoThird : ∀ c : Vec 8 F, c ≠ 0 → zornNorm c = 0 →
      (activeVectorLabels d.c c).card ≠ 5 ∧ (activeVectorLabels d.c c).card ≠ 6 ∧
        (activeVectorLabels d.c c).card ≠ 7) :
    False := by
  classical
  let S := activeLabels d x
  let A := activeLabels d p \ S
  let B := activeLabels d q \ S
  let Y := labelKernel d.b S
  have hPpart : activeLabels d p ⊆ Finset.univ \ E := by
    rw [hPartition]
    exact (Finset.subset_union_left).trans Finset.subset_union_left
  have hQpart : activeLabels d q ⊆ Finset.univ \ E := by
    rw [hPartition]
    exact (Finset.subset_union_right).trans Finset.subset_union_left
  have hEp : Disjoint E (activeLabels d p) := Finset.disjoint_left.mpr fun i hi hp =>
    (Finset.mem_sdiff.mp (hPpart hp)).2 hi
  have hEq : Disjoint E (activeLabels d q) := Finset.disjoint_left.mpr fun i hi hq =>
    (Finset.mem_sdiff.mp (hQpart hq)).2 hi
  have hPQ : Disjoint (activeLabels d p) (activeLabels d q) := by
    have hp0 : p ≠ 0 := by
      intro he
      simp [he, zornPolar] at hpq
    apply zorn_short_pair_disjoint d hp0 _ hP hQ
    intro s hs
    rw [hs, zornPolar_smul_right, zornPolar_self, hp, mul_zero, mul_zero] at hpq
    exact zero_ne_one hpq
  have hComp : Finset.univ \ S = E ∪ (A ∪ B) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, A, B]
    constructor
    · intro hi
      by_cases he : i ∈ E
      · exact Or.inl he
      · have hm : i ∈ activeLabels d p ∪ activeLabels d q ∪ C := by
          rw [← hPartition]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩
        rcases Finset.mem_union.mp hm with hpq | hc
        · rcases Finset.mem_union.mp hpq with ha | hb
          · exact Or.inr (Or.inl ⟨ha,hi⟩)
          · exact Or.inr (Or.inr ⟨hb,hi⟩)
        · exact False.elim (hi (hBridge hc))
    · rintro (he | ha | hb)
      · exact Finset.disjoint_left.mp hEinactive he
      · exact ha.2
      · exact hb.2
  have hDis : Disjoint E (A ∪ B) := by
    rw [Finset.disjoint_union_right]
    exact ⟨hEp.mono_right Finset.sdiff_subset, hEq.mono_right Finset.sdiff_subset⟩
  have hPure : (A ∪ B).card = 4 := by
    have he := congrArg Finset.card hComp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hDis, hE] at he
    change S.card = 8 at hX
    omega
  have hPairs (y : Vec 8 F) (hy : y ∈ Y) (hy0 : y ≠ 0) :
      (activeVectorLabels d.b y ∩ A).Nonempty ∧
        (activeVectorLabels d.b y ∩ B).Nonempty := by
    have hC (i : Fin 18) (hi : i ∈ C) := (mem_labelKernel _ _ _).mp hy i (hBridge hi)
    obtain ⟨⟨i, hi, hni⟩, ⟨j, hj, hnj⟩⟩ :=
      spin_bridge_support_hits_both_shorts d p q z hp hq hpq hpz hqz hz C hP hQ hZsupport y hy0 hC
    have hiS : i ∉ S := fun h => hni ((mem_labelKernel _ _ _).mp hy i h)
    have hjS : j ∉ S := fun h => hnj ((mem_labelKernel _ _ _).mp hy j h)
    exact ⟨⟨i, Finset.mem_inter.mpr
      ⟨(mem_activeVectorLabels _ _ _).mpr hni, Finset.mem_sdiff.mpr ⟨hi,hiS⟩⟩⟩,
      ⟨j, Finset.mem_inter.mpr
        ⟨(mem_activeVectorLabels _ _ _).mpr hnj, Finset.mem_sdiff.mpr ⟨hj,hjS⟩⟩⟩⟩
  have hRank (U : Finset (Fin 18)) (hUE : 5 ≤ (U ∩ E).card)
      (hUA : (U ∩ A).Nonempty) (hUB : (U ∩ B).Nonempty) :
      7 ≤ finrank F (labelSpan (F := F) d.a U) := by
    obtain ⟨i,hi⟩ := hUA
    obtain ⟨j,hj⟩ := hUB
    obtain ⟨hiU,hiA⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjU,hjB⟩ := Finset.mem_inter.mp hj
    exact rank_seven_of_five_circuit_labels_and_two_short_labels d p q E U hEp hEq hPQ
      hFiveFirst hUE i j (Finset.mem_inter.mpr ⟨hiU, (Finset.mem_sdiff.mp hiA).1⟩)
      (Finset.mem_inter.mpr ⟨hjU, (Finset.mem_sdiff.mp hjB).1⟩)
  have hThird : 5 ≤ finrank F (labelSpan (F := F) d.c E) := by
    obtain ⟨I,hIE,hI⟩ := Finset.exists_subset_card_eq (show 5 ≤ E.card by omega)
    exact (hFiveThird I hI).symm.le.trans (Submodule.finrank_mono (labelSpan_mono d.c hIE))
  exact smooth_pencil_erasure_contradiction d x hx0 hxq S E A B rfl hX hE hPure hDis hComp Y rfl
    (fun _ hy hy0 => zorn_second_kernel_min_activity d hx0 hxq hX hNoSecond
      (fun c hc hcq => ⟨(hNoThird c hc hcq).1,(hNoThird c hc hcq).2.1⟩) hy hy0)
    hPairs hRank hThird
    (fun W hW hSing => zorn_output_null_pencil_support_ge_nine d W hW hSing hNoFirst
      (fun b hb hbq => ⟨(hNoSecond b hb hbq).1,(hNoSecond b hb hbq).2.1⟩) hNoThird)

end OctonionRank
