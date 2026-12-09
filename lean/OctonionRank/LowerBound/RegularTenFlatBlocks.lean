import OctonionRank.LowerBound.RegularTenFlatLocal
import OctonionRank.LowerBound.RegularTenFlatData

/-! Extraction of the paired off-diagonal data and of the diagonal-block constraints
from a canonical regular ten-label flat. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Embedding of the six-space `X` of inputs `(0,u,v,0)`. -/
def regularTenFlatEmbed (v : Vec 6 F) : Vec 8 F := ![0, v 0, v 1, v 2, v 3, v 4, v 5, 0]

/-- Reindexing of the last coordinate block, `(7,4,5,6)`. -/
def regularTenFlatLastIndex : Fin 4 → Fin 8 := ![7, 4, 5, 6]

/-- Inclusion of the first coordinate block. -/
def regularTenFlatFirstIndex : Fin 4 → Fin 8 := ![0, 1, 2, 3]

theorem regularTenFlatLastIndex_ge (k : Fin 4) : 4 ≤ (regularTenFlatLastIndex k).val := by
  fin_cases k <;> decide

theorem regularTenFlatFirstIndex_lt (k : Fin 4) : (regularTenFlatFirstIndex k).val < 4 := by
  fin_cases k <;> decide

theorem regularTenFlat_dot_first_block {a c : Vec 8 F} (hc : ∀ j : Fin 8, 4 ≤ j.val → c j = 0) :
    dot a c = dot (fun k => a (regularTenFlatFirstIndex k)) (fun k => c (regularTenFlatFirstIndex k)) := by
  have h4 := hc 4 (by decide); have h5 := hc 5 (by decide)
  have h6 := hc 6 (by decide); have h7 := hc 7 (by decide)
  simp [dot, Fin.sum_univ_eight, Fin.sum_univ_four, regularTenFlatFirstIndex, h4, h5, h6, h7]

theorem regularTenFlat_dot_last_block {a c : Vec 8 F} (hc : ∀ j : Fin 8, j.val < 4 → c j = 0) :
    dot a c = dot (fun k => a (regularTenFlatLastIndex k)) (fun k => c (regularTenFlatLastIndex k)) := by
  have h0 := hc 0 (by decide); have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide); have h3 := hc 3 (by decide)
  simp [dot, Fin.sum_univ_eight, Fin.sum_univ_four, regularTenFlatLastIndex, h0, h1, h2, h3]
  ring

theorem zorn_embed_single_first (v : Vec 6 F) (i k : Fin 4) :
    zorn (regularTenFlatEmbed v) (Pi.single (regularTenFlatFirstIndex i) 1)
      (regularTenFlatLastIndex k) = zornAltPlus v i k := by
  fin_cases i <;> fin_cases k <;>
    simp [zorn, regularTenFlatEmbed, regularTenFlatFirstIndex, regularTenFlatLastIndex,
      zornAltPlus]

theorem zorn_embed_single_last (v : Vec 6 F) (i k : Fin 4) :
    zorn (regularTenFlatEmbed v) (Pi.single (regularTenFlatLastIndex i) 1)
      (regularTenFlatFirstIndex k) = zornAltMinus v i k := by
  fin_cases i <;> fin_cases k <;>
    simp [zorn, regularTenFlatEmbed, regularTenFlatFirstIndex, regularTenFlatLastIndex,
      zornAltMinus]

theorem zorn_embed_first_block_output (v : Vec 6 F) {y : Vec 8 F}
    (hy : ∀ j : Fin 8, 4 ≤ j.val → y j = 0) (o : Fin 8) (ho : o.val < 4) :
    zorn (regularTenFlatEmbed v) y o = 0 := by
  have h4 := hy 4 (by decide); have h5 := hy 5 (by decide)
  have h6 := hy 6 (by decide); have h7 := hy 7 (by decide)
  fin_cases o <;> simp_all [zorn, regularTenFlatEmbed]

theorem zorn_embed_last_block_output (v : Vec 6 F) {y : Vec 8 F}
    (hy : ∀ j : Fin 8, j.val < 4 → y j = 0) (o : Fin 8) (ho : 4 ≤ o.val) :
    zorn (regularTenFlatEmbed v) y o = 0 := by
  have h0 := hy 0 (by decide); have h1 := hy 1 (by decide)
  have h2 := hy 2 (by decide); have h3 := hy 3 (by decide)
  fin_cases o <;> simp_all [zorn, regularTenFlatEmbed]

section Canonical

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

theorem regularTenFlat_sum_over_flat {M : Type*} [AddCommMonoid M]
    (h : ZornRegularTenFlatCanonical d T) (f : Fin 18 → M) (hf : ∀ t ∉ T, f t = 0) :
    ∑ t, f t = ∑ i : Fin 10, f (T.orderEmbOfFin h.2.1 i) := by
  rw [sum_eq_sum_of_vanishing T f hf]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ T h.2.1]
  rw [Finset.sum_map]
  rfl

theorem regularTenFlat_not_mem_flat [CharP F 2] (h : ZornRegularTenFlatCanonical d T) {t : Fin 18}
    (ht : t ∉ T) : t ∈ regularTenFlatFirstLocal d ∨ t ∈ regularTenFlatLastLocal d := by
  have hu := (regularTenFlat_local_cards h).2.2.1
  have : t ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
  rw [← hu] at this
  exact Finset.mem_union.mp this

/-- The paired data of a canonical regular ten-label flat. -/
noncomputable def regularTenFlatPairedData [CharP F 2] (h : ZornRegularTenFlatCanonical d T) :
    RegularPairedData F where
  α i := ![d.a (T.orderEmbOfFin h.2.1 i) 1, d.a (T.orderEmbOfFin h.2.1 i) 2,
    d.a (T.orderEmbOfFin h.2.1 i) 3, d.a (T.orderEmbOfFin h.2.1 i) 4,
    d.a (T.orderEmbOfFin h.2.1 i) 5, d.a (T.orderEmbOfFin h.2.1 i) 6]
  x i k := d.b (T.orderEmbOfFin h.2.1 i) (regularTenFlatFirstIndex k)
  y i k := d.c (T.orderEmbOfFin h.2.1 i) (regularTenFlatLastIndex k)
  x' i k := d.b (T.orderEmbOfFin h.2.1 i) (regularTenFlatLastIndex k)
  y' i k := d.c (T.orderEmbOfFin h.2.1 i) (regularTenFlatFirstIndex k)
  plus v j k := by
    have hz := congrFun (zorn_eq_decomposition_sum d (regularTenFlatEmbed v)
      (Pi.single (regularTenFlatFirstIndex j) 1)) (regularTenFlatLastIndex k)
    rw [zorn_embed_single_first] at hz
    rw [hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot_single_right]
    rw [regularTenFlat_sum_over_flat h]
    · apply Finset.sum_congr rfl
      intro i _
      simp [dot, Fin.sum_univ_eight, Fin.sum_univ_six, regularTenFlatEmbed]
    · intro t ht
      rcases regularTenFlat_not_mem_flat h ht with h0 | h7
      · rw [(regularTenFlat_firstLocal_support h h0 _ (regularTenFlatLastIndex_ge k)).2, mul_zero]
      · rw [(regularTenFlat_lastLocal_support h h7 _ (regularTenFlatFirstIndex_lt j)).1,
          mul_zero, zero_mul]
  minus v j k := by
    have hz := congrFun (zorn_eq_decomposition_sum d (regularTenFlatEmbed v)
      (Pi.single (regularTenFlatLastIndex j) 1)) (regularTenFlatFirstIndex k)
    rw [zorn_embed_single_last] at hz
    rw [hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot_single_right]
    rw [regularTenFlat_sum_over_flat h]
    · apply Finset.sum_congr rfl
      intro i _
      simp [dot, Fin.sum_univ_eight, Fin.sum_univ_six, regularTenFlatEmbed]
    · intro t ht
      rcases regularTenFlat_not_mem_flat h ht with h0 | h7
      · rw [(regularTenFlat_firstLocal_support h h0 _ (regularTenFlatLastIndex_ge j)).1,
          mul_zero, zero_mul]
      · rw [(regularTenFlat_lastLocal_support h h7 _ (regularTenFlatFirstIndex_lt k)).2, mul_zero]
  six S hS v hv := by
    classical
    let S' := S.map (T.orderEmbOfFin h.2.1).toEmbedding
    have hS' : S'.card = 6 := by rw [Finset.card_map, hS]
    have hSix := (h.1 S' hS').1
    have hSub : S' ⊆ T := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ht
      exact Finset.orderEmbOfFin_mem T h.2.1 i
    have hDim := labelKernel_finrank d.a S'
    rw [hSix] at hDim
    let e0 : Vec 8 F := Pi.single 0 1
    let e7 : Vec 8 F := Pi.single 7 1
    have hPair : LinearIndependent F ![e0, e7] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrFun hst 0
      have h7 := congrFun hst 7
      simp [e0, e7] at h0 h7
      exact ⟨h0, h7⟩
    have hSpan : Submodule.span F (Set.range ![e0, e7]) ≤ labelKernel d.a S' := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, mem_labelKernel]
      intro t ht
      obtain ⟨h0, h7⟩ := h.2.2.2 t (hSub ht)
      fin_cases k
      · simp [e0, dot_single_right, h0]
      · simp [e7, dot_single_right, h7]
    have hEq := Submodule.eq_of_le_of_finrank_eq hSpan (by
      rw [finrank_span_eq_card hPair, Fintype.card_fin]; omega)
    have hMem : regularTenFlatEmbed v ∈ labelKernel d.a S' := by
      rw [mem_labelKernel]
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
      have := hv i hi
      simpa [dot, Fin.sum_univ_six, Fin.sum_univ_eight, regularTenFlatEmbed] using this
    rw [← hEq, Submodule.mem_span_range_iff_exists_fun] at hMem
    obtain ⟨c, hc⟩ := hMem
    funext k
    have := congrFun hc (k.succ.castSucc)
    fin_cases k <;> simpa [e0, e7, Fin.sum_univ_two, regularTenFlatEmbed] using this.symm

end Canonical

end OctonionRank
