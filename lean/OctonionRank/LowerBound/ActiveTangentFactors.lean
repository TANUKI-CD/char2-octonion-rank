import OctonionRank.LowerBound.NoShortSupport
import OctonionRank.LowerBound.TwoTangentCorrections

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

theorem tangentLabelOutput_range
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (I : Finset (Fin r)) :
    (tangentLabelOutput d I).range = labelSpan (F := F) d.c I := by
  classical
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    let j : I := ⟨i, hi⟩
    refine ⟨Pi.single j 1, ?_⟩
    change (∑ k : I, (Pi.single j 1 : I → F) k • d.c k) = d.c i
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      simp [hk]
    · simp

theorem tangentLabelInput_ker
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (p : Vec 8 F)
    (I : Finset (Fin r)) (hp : ∀ i ∈ I, dot (d.a i) p ≠ 0) :
    (tangentLabelInput d p I).ker = labelKernel d.b I := by
  ext v
  rw [LinearMap.mem_ker, mem_labelKernel]
  constructor
  · intro h i hi
    have ha := congrFun h ⟨i, hi⟩
    change dot (d.a i) p * dot (d.b i) v = 0 at ha
    exact (mul_eq_zero.mp ha).resolve_left (hp i hi)
  · intro h
    funext i
    change dot (d.a i) p * dot (d.b i) v = 0
    rw [h i i.2, mul_zero]

theorem null_left_kernel_finrank {p : Vec 8 F} (hp : p ≠ 0) (hn : zornNorm p = 0) :
    finrank F (zornLeft p).ker = 4 := by
  have h := (zornLeft p).finrank_range_add_finrank_ker
  rw [zornLeft_four_at_null hp hn, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem tangent_active_exact
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {p : Vec 8 F}
    (hp : p ≠ 0) (hn : zornNorm p = 0)
    (hI : (activeLabels d p).card = 12)
    (hb : labelSpan (F := F) d.b (activeLabels d p) = ⊤)
    (hc : labelSpan (F := F) d.c (activeLabels d p) = ⊤) :
    (tangentLabelOutput d (activeLabels d p)).ker =
      (zornLeft p).ker.map (tangentLabelInput d p (activeLabels d p)) := by
  classical
  let I := activeLabels d p
  let B := tangentLabelInput d p I
  let C := tangentLabelOutput d I
  let V := (zornLeft p).ker
  have hV : finrank F V = 4 := null_left_kernel_finrank hp hn
  have hk := labelKernel_finrank d.b I
  change labelSpan (F := F) d.b I = ⊤ at hb
  rw [hb, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hk
  have hB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [show B = tangentLabelInput d p I from rfl, tangentLabelInput_ker d p I
      (fun i hi => (mem_activeLabels d p i).mp hi)]
    apply Submodule.finrank_eq_zero.mp
    omega
  have hC : C.range = ⊤ := by
    rw [show C = tangentLabelOutput d I from rfl, tangentLabelOutput_range d I]
    exact hc
  have hd := C.finrank_range_add_finrank_ker
  rw [hC, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hd
  change I.card = 12 at hI
  have hle : V.map B ≤ C.ker := by
    rintro _ ⟨v, hv, rfl⟩
    change C (B v) = 0
    rw [show C = tangentLabelOutput d I from rfl, show B = tangentLabelInput d p I from rfl,
      tangentLabel_anchor d I (fun i hi => by simpa [I, mem_activeLabels] using hi)]
    exact hv
  have hf := (Submodule.equivMapOfInjective B hB V).finrank_eq
  change C.ker = V.map B
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

end OctonionRank
