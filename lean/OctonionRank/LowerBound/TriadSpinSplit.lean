import OctonionRank.LowerBound.TriadColumnRanks
import OctonionRank.LowerBound.SpinInvariantPlanes
import OctonionRank.LowerBound.SpinTermGroups

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem synthesis_range_eq_labelSpan_columns {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F V]
    (C : (ι → F) →ₗ[F] V) :
    C.range = labelSpan (F := F) (fun i => C (Pi.single i 1)) Finset.univ := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [linearMap_as_sum_columns]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,Finset.mem_univ _,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,rfl⟩

theorem conic_term_ranks_eq_original_label_ranks
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (J : Finset (Fin 18)) :
    finrank F (conicTermInput d J).range = finrank F (labelSpan (F := F) d.b J) ∧
    finrank F (conicTermOutput d J).range = finrank F (labelSpan (F := F) d.c J) := by
  classical
  let C := inputTermColumns d J
  have hC : C.range = (conicTermInput d J).dualMap.range := by
    change ((conicTermInput d J).dualMap.comp termCoordinateDual.toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hB : finrank F C.range = finrank F (conicTermInput d J).range :=
    (congrArg (fun S : Submodule F (Dual F (Vec 8 F)) => finrank F S) hC).trans
      (LinearMap.finrank_range_dualMap_eq_finrank_range _)
  have hB' : C.range = labelSpan (F := F) (fun i : J => termCoordinateDual (d.b i.1)) Finset.univ := by
    rw [synthesis_range_eq_labelSpan_columns]
    have he : (fun i : J => C (Pi.single i 1)) = fun i => termCoordinateDual (d.b i.1) :=
      funext fun i => (input_term_column_at_single d J i).trans (term_coordinate_dual_eq_dot _).symm
    rw [he]
  constructor
  · rw [← hB,hB']
    let φ : Vec 8 F ≃ₗ[F] Dual F (Vec 8 F) := termCoordinateDual
    change finrank F (labelSpan (F := F) (fun i : J => φ.toLinearMap (d.b i.1)) Finset.univ) = _
    rw [← map_labelSpan,labelSpan_subtype_univ]
    exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.symm
  · rw [synthesis_range_eq_labelSpan_columns]
    have he : (fun i : J => conicTermOutput d J (Pi.single i 1)) = fun i => d.c i.1 :=
      funext (output_term_column_at_single d J)
    rw [he,labelSpan_subtype_univ]

theorem conic_triad_spin_split
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (E : Finset (Fin 18)) (hE : E.card = 6) (hz : zornNorm z ≠ 0)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (hSpin : ∀ (s t r : F) (u v : Vec 4 F),
      zorn (s • p + t • q + r • z) (e (u,v)) = f (s • u + r • v,r • u + t • v))
    (D : Fin 4 → Finset ↥(Finset.univ \ E))
    (hDis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hCover : Finset.univ.biUnion D = Finset.univ)
    (hCard : ∀ i, (D i).card = 3)
    (hRank : ∀ i,
      finrank F (labelSpan (F := F) (conicInputGaleRow d (Finset.univ \ E)) (D i)) = 1 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d (Finset.univ \ E)) (D i)) = 1) :
    let L := Finset.univ \ E
    let j : L ↪ Fin 18 := Function.Embedding.subtype _
    let S (i : Fin 4) := (D i).map j
    ∃ u : Fin 4 → Vec 4 F,
      LinearIndependent F u ∧ (∀ i, u i ≠ 0) ∧
      (∀ i l, l ∈ S i →
        f.symm (d.c l) ∈ (Submodule.span F {u i}).prod (Submodule.span F {u i})) ∧
      (∀ i j, i ≠ j → ∀ l ∈ S i, ∀ v ∈ (Submodule.span F {u j}).prod (Submodule.span F {u j}),
        dot (d.b l) (e v) = 0) ∧
      ∀ i l, l ∈ S i → ∃ s t r : F,
        dot (d.b l) (e (u i,0)) • f.symm (d.c l) = (s • u i,r • u i) ∧
        dot (d.b l) (e (0,u i)) • f.symm (d.c l) = (r • u i,t • u i) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  let S (i : Fin 4) := (D i).map j
  let B (i : Fin 4) := (conicTermInput d (S i)).comp e.toLinearMap
  let C (i : Fin 4) := f.symm.toLinearMap.comp (conicTermOutput d (S i))
  let A (x : Vec 8 F) (i : Fin 4) := termDiagonal (fun l : S i => dot (d.a l.1) x)
  have hCols := triad_partition_opposing_column_ranks d E hE z hz
    (fun l hl => (hEzero l hl).2.2) D hDis hCover hCard hRank
  have hB (i : Fin 4) : finrank F (B i).range ≤ 2 := by
    change finrank F ((conicTermInput d (S i)).comp e.toLinearMap).range ≤ 2
    rw [LinearMap.range_comp_of_range_eq_top _ e.range,(conic_term_ranks_eq_original_label_ranks d (S i)).1]
    change finrank F (labelSpan (F := F) d.b ((D i).map j)) ≤ 2
    rw [← labelSpan_reindex_map]
    exact (hCols i).1
  have hC (i : Fin 4) : finrank F (C i).range ≤ 2 := by
    change finrank F (f.symm.toLinearMap.comp (conicTermOutput d (S i))).range ≤ 2
    rw [LinearMap.range_comp, ← (Submodule.equivMapOfInjective f.symm.toLinearMap f.symm.injective _).finrank_eq,
      (conic_term_ranks_eq_original_label_ranks d (S i)).2]
    change finrank F (labelSpan (F := F) d.c ((D i).map j)) ≤ 2
    rw [← labelSpan_reindex_map]
    exact (hCols i).2
  have hUnion : Finset.univ.biUnion S = L := by
    ext l
    constructor
    · intro h
      obtain ⟨i,_,hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hl
      exact v.2
    · intro h
      have h' : (⟨l,h⟩ : L) ∈ Finset.univ.biUnion D := hCover.symm ▸ Finset.mem_univ _
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h'
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_map.mpr ⟨⟨l,h⟩,hi,rfl⟩⟩
  have hSep : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S := by
    intro i _ k _ hik
    apply Finset.disjoint_left.mpr
    intro l hi hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hk
    exact Finset.disjoint_left.mp (hDis i k hik) hx (j.injective he ▸ hy)
  have hLocal (x : Vec 8 F) (hX : ∀ l ∈ E, dot (d.a l) x = 0) (w : Vec 4 F × Vec 4 F) :
      ∑ i, C i (A x i (B i w)) = f.symm (zorn x (e w)) := by
    have hSub : activeLabels d x ⊆ L := fun i hi => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun he => (mem_activeLabels _ _ _).mp hi (hX i he)⟩
    have hSum := spin_term_sum_on_active d e f x w L hSub
    rw [Finset.sum_coe_sort L (fun i => (dot (d.a i) x * dot (d.b i) (e w)) • f.symm (d.c i)),
      ← hUnion,Finset.sum_biUnion hSep] at hSum
    rw [← hSum]
    apply Finset.sum_congr rfl
    intro i _
    change f.symm (conicTermOutput d (S i) (A x i (B i w))) = _
    rw [conicTermOutput_apply,map_sum]
    simp only [map_smul]
    change (∑ l : S i, (dot (d.a l.1) x * dot (d.b l.1) (e w)) • f.symm (d.c l.1)) = _
    rw [Finset.sum_coe_sort (S i)
      (fun l => (dot (d.a l) x * dot (d.b l) (e w)) • f.symm (d.c l))]
  have hId (w : Vec 4 F × Vec 4 F) : w = ∑ i, C i (A (p+q) i (B i w)) := by
    rw [hLocal (p+q) (fun i hi => ?_) w]
    · have he : zorn (p+q) (e w) = f w := by simpa using hSpin 1 1 0 w.1 w.2
      rw [he,f.symm_apply_apply]
    · change dotLinear (d.a i) (p+q) = 0
      rw [map_add]
      change dot (d.a i) p + dot (d.a i) q = 0
      rw [(hEzero i hi).1,(hEzero i hi).2.1,zero_add]
  obtain ⟨hCrank,hZero,hPres⟩ := grouped_spin_slices_preserve_identity_summands
    (Fintype.card_fin 4) B C hB hC (A (p+q)) hId
  have hW (i : Fin 4) : ∃ u : Vec 4 F, u ≠ 0 ∧
      (C i).range = (Submodule.span F {u}).prod (Submodule.span F {u}) := by
    apply spin_invariant_twoSpace_is_copy_line _ (hCrank i)
    · intro u v hw
      have h := hPres (A p) i (u,v) hw
      rw [hLocal p (fun l hl => (hEzero l hl).1)] at h
      have he : zorn p (e (u,v)) = f (u,0) := by simpa using hSpin 1 0 0 u v
      rwa [he,f.symm_apply_apply] at h
    · intro u v hw
      have h := hPres (A q) i (u,v) hw
      rw [hLocal q (fun l hl => (hEzero l hl).2.1)] at h
      have he : zorn q (e (u,v)) = f (0,v) := by simpa using hSpin 0 1 0 u v
      rwa [he,f.symm_apply_apply] at h
    · intro u v hw
      have h := hPres (A z) i (u,v) hw
      rw [hLocal z (fun l hl => (hEzero l hl).2.2)] at h
      have he : zorn z (e (u,v)) = f (v,u) := by simpa using hSpin 0 0 1 u v
      rwa [he,f.symm_apply_apply] at h
  choose u hn hu using hW
  have hTop : Submodule.span F (Set.range u) = ⊤ := by
    apply top_unique
    intro t _
    have h := congrArg Prod.fst (hId (t,0))
    rw [Prod.fst_sum] at h
    change t = _ at h
    rw [h]
    apply Submodule.sum_mem
    intro i _
    have he : C i (A (p+q) i (B i (t,0))) ∈ (C i).range := ⟨_,rfl⟩
    rw [hu i] at he
    have hMem : u i ∈ Set.range u := ⟨i,rfl⟩
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr hMem) he.1
  have hInd : LinearIndependent F u := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 4) = finrank F (Submodule.span F (Set.range u))
    rw [hTop,finrank_top,Module.finrank_fintype_fun_eq_card]
  refine ⟨u,hInd,hn,fun i l hl => ?_,fun i j hij l hl v hv => ?_,fun i l hl => ?_⟩
  · have h : f.symm (d.c l) ∈ (C i).range := by
      refine ⟨Pi.single (⟨l,hl⟩ : S i) 1,?_⟩
      change f.symm (conicTermOutput d (S i) (Pi.single (⟨l,hl⟩ : S i) 1)) = _
      rw [output_term_column_at_single]
    exact hu i ▸ h
  · have h := hZero i j hij v ((hu j).symm ▸ hv)
    exact congrFun h ⟨l,hl⟩
  · let frame : F × F × F →ₗ[F] Vec 8 F :=
      (LinearMap.fst F F (F × F)).smulRight p +
        ((LinearMap.fst F F F).comp (LinearMap.snd F F (F × F))).smulRight q +
        ((LinearMap.snd F F F).comp (LinearMap.snd F F (F × F))).smulRight z
    have hFrame (a : F × F × F) : frame a = a.1 • p + a.2.1 • q + a.2.2 • z := rfl
    let coeff : (F × F × F) →ₗ[F] (S i → F) :=
      LinearMap.pi fun k : S i => (dotLinear (d.a k.1)).comp frame
    have hRestrict (a : F × F × F) (w : Vec 4 F × Vec 4 F)
        (hw : w ∈ (C i).range) :
        C i (termDiagonal (coeff a) (B i w)) =
          (a.1 • w.1 + a.2.2 • w.2,a.2.2 • w.1 + a.2.1 • w.2) := by
      change C i (A (frame a) i (B i w)) = _
      have hEframe (k : Fin 18) (hk : k ∈ E) : dot (d.a k) (frame a) = 0 := by
        obtain ⟨hp,hq,hz⟩ := hEzero k hk
        change dotLinear (d.a k) (frame a) = 0
        rw [hFrame,map_add,map_add,map_smul,map_smul,map_smul]
        change a.1 * dot (d.a k) p + a.2.1 * dot (d.a k) q + a.2.2 * dot (d.a k) z = 0
        rw [hp,hq,hz]
        ring
      have h := hLocal (frame a) hEframe w
      rw [Finset.sum_eq_single i] at h
      · exact h.trans ((congrArg f.symm (hSpin a.1 a.2.1 a.2.2 w.1 w.2)).trans
          (f.symm_apply_apply _))
      · intro j _ hji
        rw [hZero j i hji w hw,map_zero,map_zero]
      · simp
    have hTop : (u i,0) ∈ (C i).range := by
      rw [hu i]
      exact ⟨Submodule.subset_span (by simp),Submodule.zero_mem _⟩
    have hBottom : (0,u i) ∈ (C i).range := by
      rw [hu i]
      exact ⟨Submodule.zero_mem _,Submodule.subset_span (by simp)⟩
    have hInj : Function.Injective coeff := by
      apply LinearMap.ker_eq_bot.mp
      refine le_antisymm ?_ bot_le
      intro a ha
      have ha' : coeff a = 0 := ha
      have ht := hRestrict a (u i,0) hTop
      have hb := hRestrict a (0,u i) hBottom
      have hZ : termDiagonal (0 : S i → F) = 0 := by
        apply LinearMap.ext
        intro v
        funext k
        change (0 : F) * v k = 0
        exact zero_mul _
      simp only [ha',hZ,LinearMap.zero_apply,map_zero,smul_zero,add_zero,zero_add] at ht hb
      exact (Submodule.mem_bot F).mpr (Prod.ext
        ((smul_eq_zero.mp (congrArg Prod.fst ht).symm).resolve_right (hn i))
        (Prod.ext ((smul_eq_zero.mp (congrArg Prod.snd hb).symm).resolve_right (hn i))
          ((smul_eq_zero.mp (congrArg Prod.snd ht).symm).resolve_right (hn i))))
    have hDim : finrank F (F × F × F) = finrank F (S i → F) := by
      rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,
        Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_map,hCard]
    obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
      (Pi.single (⟨l,hl⟩ : S i) 1)
    have hOne (w : Vec 4 F × Vec 4 F) :
        C i (termDiagonal (coeff a) (B i w)) = dot (d.b l) (e w) • f.symm (d.c l) := by
      rw [ha]
      change f.symm (conicTermOutput d (S i)
        (termDiagonal (Pi.single (⟨l,hl⟩ : S i) 1) (B i w))) = _
      rw [conicTermOutput_apply,map_sum]
      simp only [map_smul]
      change (∑ k : S i, ((Pi.single (⟨l,hl⟩ : S i) (1 : F) : S i → F) k * dot (d.b k.1) (e w)) •
        f.symm (d.c k.1)) = _
      rw [Finset.sum_eq_single (⟨l,hl⟩ : S i)]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    refine ⟨a.1,a.2.1,a.2.2,?_,?_⟩
    · simpa [hOne] using hRestrict a (u i,0) hTop
    · simpa [hOne] using hRestrict a (0,u i) hBottom

end OctonionRank
