import OctonionRank.LowerBound.NoShortSupport
import OctonionRank.LowerBound.SixWiseFlatDeletion

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

theorem not_mem_sup_singleton {U : Submodule F (Vec 8 F)} {x y : Vec 8 F}
    (hx : x ∉ U) (hy : y ∉ U ⊔ Submodule.span F {x}) :
    x ∉ U ⊔ Submodule.span F {y} := by
  intro h
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, zero_smul, add_zero] at huw
    exact hx (huw ▸ hu)
  apply hy
  have hsub := (U ⊔ Submodule.span F {x}).sub_mem
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
    (Submodule.mem_sup_left hu)
  have heq : s⁻¹ • (x - u) = y := by
    rw [← huw, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  exact heq ▸ (U ⊔ Submodule.span F {x}).smul_mem s⁻¹ hsub

theorem finrank_sup_singleton_le (U : Submodule F (Vec 8 F)) (x : Vec 8 F) :
    finrank F ↥(U ⊔ Submodule.span F {x}) ≤ finrank F U + 1 := by
  have h := Submodule.finrank_add_le_finrank_add_finrank U (Submodule.span F {x})
  by_cases hx : x = 0
  · rw [hx, Submodule.span_zero_singleton, sup_bot_eq]
    omega
  · rwa [finrank_span_singleton hx] at h

variable [CharP F 2] [IsAlgClosed F]
variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

theorem labels_outside_separate (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (hShort : ZornNoShort d) (U : Submodule F (Vec 8 F)) (hU : finrank F U ≤ 6)
    (x : Vec 8 F) (hx : x ≠ 0) : ∃ i, d.a i ∉ U ∧ dot (d.a i) x ≠ 0 := by
  classical
  let I : Finset (Fin 18) := Finset.univ.filter fun i => d.a i ∈ U
  have hle : labelSpan (F := F) d.a I ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hcard : I.card ≤ 7 := card_le_seven_of_rank_le_six d.a
    (fun J hJ => zorn_eight_first_rank_ge_seven d hS hN J hJ)
    ((Submodule.finrank_mono hle).trans hU)
  have hcomp : 11 ≤ Iᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have htop := (eleven_spans_of_no_short d hS hShort hcomp).1
  by_contra! h
  have hker : x ∈ labelKernel d.a Iᶜ := by
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    exact h i (by simpa [I] using hi)
  have hfin := labelKernel_finrank d.a Iᶜ
  rw [htop, finrank_top] at hfin
  have hd : finrank F (Vec 8 F) = 8 := by simp [Module.finrank_fintype_fun_eq_card]
  rw [hd] at hfin
  have hbot : labelKernel d.a Iᶜ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [hbot] at hker
  exact hx ((Submodule.mem_bot F).mp hker)

/-- Four labels with regular annihilator can be chosen so that their span
together with two prescribed labels avoids a prescribed covector. -/
theorem regular_deletion_avoiding (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (hShort : ZornNoShort d) (i j : Fin 18) (w : Vec 8 F)
    (hw : w ∉ labelSpan (F := F) d.a {i, j}) :
    ∃ R : Finset (Fin 18), R.card = 4 ∧
      Disjoint R {i, j} ∧
      ZornPolarRegular (labelKernel d.a R) ∧
      w ∉ labelSpan (F := F) d.a (R ∪ {i, j}) := by
  classical
  let W := labelSpan (F := F) d.a {i, j}
  let V := Submodule.span F {w}
  let S (i : Fin 18) := Submodule.span F {d.a i}
  let x : Vec 8 F := Pi.single 0 1
  have hx : x ≠ 0 := by
    intro h
    have hz := congrFun h 0
    simp [x] at hz
  have hW : finrank F W ≤ 2 := (finrank_labelSpan_le_card d.a _).trans
    (Finset.card_insert_le .. |>.trans (by simp))
  have hV : finrank F ↥(W ⊔ V) ≤ 3 := (finrank_sup_singleton_le W w).trans (by omega)
  obtain ⟨p, hp, hp0⟩ := labels_outside_separate d hS hN hShort (W ⊔ V)
    (hV.trans (by decide)) x hx
  have hpne : polarDualCoordinates (d.a p) ≠ 0 := by
    intro hz
    rw [dot_polarDualCoordinates, hz] at hp0
    apply hp0
    simp [zornPolar]
  have hpw : w ∉ W ⊔ S p := not_mem_sup_singleton hw hp
  let U₁ := W ⊔ S p
  have hU₁ : finrank F ↥(U₁ ⊔ V) ≤ 4 := by
    rw [show U₁ ⊔ V = (W ⊔ V) ⊔ S p by dsimp [U₁]; ac_rfl]
    exact (finrank_sup_singleton_le _ _).trans (by omega)
  obtain ⟨q, hq, hpq⟩ := labels_outside_separate d hS hN hShort (U₁ ⊔ V)
    (hU₁.trans (by decide)) _ hpne
  have hpq' : zornPolar (polarDualCoordinates (d.a p)) (polarDualCoordinates (d.a q)) ≠ 0 := by
    rw [zornPolar_symm, ← dot_polarDualCoordinates]
    exact hpq
  have hqw : w ∉ U₁ ⊔ S q := not_mem_sup_singleton hpw hq
  let U₂ := U₁ ⊔ S q
  have hU₂ : finrank F ↥(U₂ ⊔ V) ≤ 5 := by
    rw [show U₂ ⊔ V = (U₁ ⊔ V) ⊔ S q by dsimp [U₂]; ac_rfl]
    exact (finrank_sup_singleton_le _ _).trans (by omega)
  obtain ⟨r, hr, _⟩ := labels_outside_separate d hS hN hShort (U₂ ⊔ V)
    (hU₂.trans (by decide)) x hx
  have hrw : w ∉ U₂ ⊔ S r := not_mem_sup_singleton hqw hr
  let U₃ := U₂ ⊔ S r
  have hU₃ : finrank F ↥(U₃ ⊔ V) ≤ 6 := by
    rw [show U₃ ⊔ V = (U₂ ⊔ V) ⊔ S r by dsimp [U₃]; ac_rfl]
    exact (finrank_sup_singleton_le _ _).trans (by omega)
  let E := Finset.univ.filter fun l => d.a l ∉ U₃ ⊔ V
  have hE (y : Vec 8 F) (hy : y ≠ 0) : ∃ l ∈ E, dot (d.a l) y ≠ 0 := by
    obtain ⟨l, hl, ht⟩ := labels_outside_separate d hS hN hShort _ hU₃ y hy
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, ht⟩
  have hrPair (a b : F) : polarDualCoordinates (d.a r) ≠
      a • polarDualCoordinates (d.a p) + b • polarDualCoordinates (d.a q) := by
    intro h
    apply hr
    have hh := congrArg polarDualCoordinatesLinear h
    simp only [map_add, map_smul] at hh
    change polarDualCoordinates (polarDualCoordinates (d.a r)) =
      a • polarDualCoordinates (polarDualCoordinates (d.a p)) +
        b • polarDualCoordinates (polarDualCoordinates (d.a q)) at hh
    simp only [polarDualCoordinates_involutive] at hh
    apply Submodule.mem_sup_left
    rw [hh]
    exact U₂.add_mem
      (U₂.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _)))))
      (U₂.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨s, hs, hcard, _, hreg⟩ := zorn_regular_quadruple_core d
    (fun J hJ => (hS J hJ).1) E hE p q r hpq' hrPair
  have hs' := (Finset.mem_filter.mp hs).2
  have hsw : w ∉ U₃ ⊔ S s := not_mem_sup_singleton hrw hs'
  refine ⟨{p, q, r, s}, hcard, ?_, hreg, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro l hl hl'
    have hlW : d.a l ∈ W := Submodule.subset_span ⟨l, hl', rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hp (Submodule.mem_sup_left hlW)
    · exact hq (Submodule.mem_sup_left (Submodule.mem_sup_left hlW))
    · exact hr (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hlW)))
    · exact hs' (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_sup_left hlW))))
  · rw [labelSpan_union, labelSpan_insert, labelSpan_insert, labelSpan_insert,
      show labelSpan (F := F) d.a {s} = S s by simp [labelSpan, S]]
    convert hsw using 2
    dsimp [U₃, U₂, U₁, W, S]
    ac_rfl

end SixWiseFlat
end OctonionRank
