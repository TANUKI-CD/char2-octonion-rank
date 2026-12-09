import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_conic_gale_weighted_pairing_zero
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    ∀ g : (conicTermInput d L).range.dualAnnihilator,
    ∀ f : (conicTermOutput d L).ker,
      (∑ i : A, (dot (d.a i.1.1) z)⁻¹ * conicOutputGaleRow d L i.1 f * conicInputGaleRow d L i.1 g) = 0 := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  let a (i : A) := dot (d.a i.1.1) z
  let D := termDiagonal a
  intro g f
  have hEq : (B.range.comap J).map D = C.ker.map P :=
    zorn_simple_conic_root_gale_image d p q z hp hq hpq hpz hqz hz E hE hEzero t
  have hmem : P f.1 ∈ (B.range.comap J).map D := by
    rw [hEq]
    exact ⟨f.1,f.2,rfl⟩
  obtain ⟨u,hu,he⟩ := hmem
  have hg : g.1 (J u) = 0 := by
    have h := g.2
    rw [Submodule.mem_dualAnnihilator] at h
    exact h _ hu
  have he' (i : A) : u i = (a i)⁻¹ * conicOutputGaleRow d L i.1 f := by
    have hi : a i ≠ 0 :=
      zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE hEzero
        i.1.1 (Finset.mem_sdiff.mp i.1.2).2
    have h : a i * u i = conicOutputGaleRow d L i.1 f := congrFun he i
    rw [← h,← mul_assoc,inv_mul_cancel₀ hi,one_mul]
  have hSum : g.1 (J u) = ∑ i : A, u i * conicInputGaleRow d L i.1 g := by
    have h := linearMap_as_sum_columns (g.1.comp J) u
    change g.1 (J u) = _ at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    change u i * g.1 (J (Pi.single i 1)) = u i * g.1 (Pi.single i.1 1)
    rw [show J (Pi.single i 1) = Pi.single i.1 1 from termEmbedding_single A i]
  rw [hSum] at hg
  change (∑ i : A, (a i)⁻¹ * conicOutputGaleRow d L i.1 f * conicInputGaleRow d L i.1 g) = 0
  simpa only [he'] using hg

omit [CharP F 2] [IsAlgClosed F] in
theorem gale_three_rank_two_from_full_support_relation
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K] [Module F K] [Module.Finite F K]
    (hι : Fintype.card ι = 3) (u : ι → K) (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hRelation : ∑ i, w i • u i = 0)
    (hRank : finrank F (labelSpan (F := F) u Finset.univ) = 2)
    (i j : ι) (hij : i ≠ j) :
    2 ≤ finrank F (labelSpan (F := F) u {i,j}) := by
  classical
  let A : Finset ι := {i,j}
  let W := labelSpan (F := F) u A
  have hA : A.card = 2 := by simp [A,hij]
  have hR : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hι,hA]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hR
  have hU (l : ι) (hl : l ≠ k) : u l ∈ W := by
    have hl' : l ∈ A := by
      by_contra h
      have he : l ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      rw [hk] at he
      exact hl (Finset.mem_singleton.mp he)
    exact Submodule.subset_span ⟨l,hl',rfl⟩
  have hK : u k ∈ W := by
    have hMap := congrArg W.mkQ hRelation
    rw [map_sum,map_zero] at hMap
    simp only [map_smul] at hMap
    rw [Finset.sum_eq_single k (fun l _ hl => by
      have he : W.mkQ (u l) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hU l hl)
      rw [he,smul_zero]) (by simp)] at hMap
    exact (Submodule.Quotient.mk_eq_zero W).mp ((smul_eq_zero.mp hMap).resolve_left (hw k))
  have hTop : labelSpan (F := F) u Finset.univ ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,_,rfl⟩
    by_cases hl : l = k
    · simpa [hl] using hK
    · exact hU l hl
  exact hRank ▸ Submodule.finrank_mono hTop

omit [CharP F 2] [IsAlgClosed F] in
theorem gale_rank_one_rows_jointly_nonzero
    {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module F V]
    [Module.Finite F V]
    (g : ι → Dual F V) (hg : ∀ i, g i ≠ 0)
    (hRank : finrank F (labelSpan (F := F) g Finset.univ) = 1) :
    ∃ z : V, ∀ i, g i z ≠ 0 := by
  classical
  let i : ι := Classical.choice inferInstance
  let W := labelSpan (F := F) g Finset.univ
  have hLine : Submodule.span F {g i} = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (fun _ h => (Set.mem_singleton_iff.mp h).symm ▸
        Submodule.subset_span ⟨i,Finset.mem_univ _,rfl⟩)
    · rw [finrank_span_singleton (hg i)]
      exact hRank.le
  obtain ⟨z,hz⟩ : ∃ z, g i z ≠ 0 := by
    by_contra! h
    exact hg i (LinearMap.ext h)
  refine ⟨z,fun j => ?_⟩
  have hj : g j ∈ W := Submodule.subset_span ⟨j,Finset.mem_univ _,rfl⟩
  rw [← hLine,Submodule.mem_span_singleton] at hj
  obtain ⟨c,hc⟩ := hj
  have hc' : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact hg j hc.symm
  rw [← hc,LinearMap.smul_apply,smul_eq_mul]
  exact mul_ne_zero hc' hz

omit [CharP F 2] [IsAlgClosed F] in
theorem gale_three_rank_two_pairs_from_residue
    {ι U V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (hι : Fintype.card ι = 3) (f : ι → Dual F U) (g : ι → Dual F V)
    (hg : ∀ i, g i ≠ 0) (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hRes : ∀ x y, ∑ i, a i * f i x * g i y = 0)
    (hF : finrank F (labelSpan (F := F) f Finset.univ) = 2)
    (hG : finrank F (labelSpan (F := F) g Finset.univ) = 1)
    (i j : ι) (hij : i ≠ j) :
    2 ≤ finrank F (labelSpan (F := F) f {i,j}) := by
  classical
  let : Nonempty ι := ⟨i⟩
  obtain ⟨y,hy⟩ := gale_rank_one_rows_jointly_nonzero g hg hG
  let w (k : ι) := a k * g k y
  have hw (k : ι) : w k ≠ 0 := mul_ne_zero (ha k) (hy k)
  have hRel : ∑ k, w k • f k = 0 := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,smul_eq_mul,w,mul_assoc,mul_left_comm (g _ y),
      mul_comm (g _ y)] using hRes x y
  exact gale_three_rank_two_from_full_support_relation hι f w hw hRel hF i j hij

omit [CharP F 2] [IsAlgClosed F] in
theorem labelSpan_subtype_univ {ι V : Type*} [AddCommGroup V] [Module F V]
    (v : ι → V) (A : Finset ι) :
    labelSpan (F := F) (fun i : A => v i.1) Finset.univ = labelSpan (F := F) v A := by
  let e : A ↪ ι := Function.Embedding.subtype _
  rw [show (fun i : A => v i.1) = (fun i : A => v (e i)) from rfl,labelSpan_reindex_map]
  congr 1
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem labelSpan_subtype_pair {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module F W]
    (v : ι → W) (A : Finset ι) (i j : A) :
    labelSpan (F := F) (fun k : A => v k.1) {i,j} = labelSpan (F := F) v {i.1,j.1} := by
  let e : A ↪ ι := Function.Embedding.subtype _
  have h : ({i,j} : Finset A).map e = ({i.1,j.1} : Finset ι) := by
    rw [Finset.map_insert,Finset.map_singleton]
    rfl
  exact (labelSpan_reindex_map v e {i,j}).trans (congrArg (labelSpan (F := F) v) h)

theorem zorn_conic_cubic_rank_two_side_pairs
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : Option F) (ht : (conicZeroLabels d E p q z t).card = 3) :
    let L := Finset.univ \ E
    let A := conicZeroLabels d E p q z t
    let G := conicInputGaleRow d L
    let H := conicOutputGaleRow d L
    (finrank F (labelSpan (F := F) G A) = 1 ∧
      ∀ i j : A, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) H {i.1,j.1})) ∨
    (finrank F (labelSpan (F := F) H A) = 1 ∧
      ∀ i j : A, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) G {i.1,j.1})) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := conicZeroLabels d E p q z t
  let G := conicInputGaleRow d L
  let H := conicOutputGaleRow d L
  let w (i : A) := (dot (d.a i.1.1) z)⁻¹
  have hw (i : A) : w i ≠ 0 := inv_ne_zero
    (zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE hEzero i.1.1
      (Finset.mem_sdiff.mp i.1.2).2)
  have hNonzero := zorn_conic_actual_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero
  have hResidue := zorn_conic_gale_weighted_pairing_zero d p q z hp hq hpq hpz hqz hz E hE hEzero t
  have hSum := zorn_conic_gale_row_rank_sum d p q z hp hq hpq hpz hqz hz E hE hEzero t
  change finrank F (labelSpan (F := F) G A) + finrank F (labelSpan (F := F) H A) = A.card at hSum
  change A.card = 3 at ht
  have hPos : A.Nonempty := Finset.card_pos.mp (by omega)
  have hG := labelSpan_positive_of_nonzero (F := F) G (fun i => (hNonzero i).1) A hPos
  have hH := labelSpan_positive_of_nonzero (F := F) H (fun i => (hNonzero i).2) A hPos
  have hCard : Fintype.card A = 3 := (Fintype.card_coe A).trans ht
  let K₁ := (conicTermInput d L).range.dualAnnihilator
  let K₂ := (conicTermOutput d L).ker
  let : AddCommGroup K₁ := @Submodule.addCommGroup F (Dual F (L → F)) _ (inferInstance) _ K₁
  change (_ ∧ ∀ i j : A, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) H {i.1,j.1})) ∨
    (_ ∧ ∀ i j : A, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) G {i.1,j.1}))
  by_cases hg : finrank F (labelSpan (F := F) G A) = 1
  · have hh : finrank F (labelSpan (F := F) H A) = 2 := by omega
    refine Or.inl ⟨hg,fun i j hij => ?_⟩
    have h := gale_three_rank_two_pairs_from_residue (F := F) (U := K₂) (V := K₁) hCard
      (fun k : A => H k.1) (fun k : A => G k.1) (fun k => (hNonzero k.1).1) w hw
      (fun x y => hResidue y x) (by rw [labelSpan_subtype_univ]; exact hh)
      (by rw [labelSpan_subtype_univ]; exact hg) i j hij
    rw [labelSpan_subtype_pair (F := F) H A i j] at h
    exact h
  · have hh : finrank F (labelSpan (F := F) H A) = 1 := by omega
    have hg' : finrank F (labelSpan (F := F) G A) = 2 := by omega
    refine Or.inr ⟨hh,fun i j hij => ?_⟩
    have h' (x : (conicTermInput d L).range.dualAnnihilator) (y : (conicTermOutput d L).ker) :
        ∑ k : A, w k * G k.1 x * H k.1 y = 0 := by
      have h := hResidue x y
      change (∑ k : A, w k * H k.1 y * G k.1 x) = 0 at h
      simpa only [mul_assoc,mul_comm (H _ y)] using h
    have h := gale_three_rank_two_pairs_from_residue (F := F) (U := K₁) (V := K₂) hCard
      (fun k : A => G k.1) (fun k : A => H k.1) (fun k => (hNonzero k.1).2) w hw
      h' (by rw [labelSpan_subtype_univ]; exact hg') (by rw [labelSpan_subtype_univ]; exact hh) i j hij
    rw [labelSpan_subtype_pair (F := F) G A i j] at h
    exact h

end OctonionRank
