import OctonionRank.LowerBound.DualTangentMixedPair
import OctonionRank.LowerBound.RegularDeletionAvoidance
import OctonionRank.LowerBound.MixedCoefficientRelations
import OctonionRank.LowerBound.TermFrameMatrices

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- In the no-short case the two mixed covectors vanish on the
annihilator of a regular deletion and the two tested labels. -/
theorem mixed_pair_on_deleted_plane
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    (R : Finset (Fin 18)) (hR : R.card = 4)
    (hReg : ZornPolarRegular (labelKernel d.a R))
    (i j : Fin 18) (hij : i ≠ j) (hDis : Disjoint R {i, j})
    {w : Vec 8 F} (hw : w ∈ labelKernel d.a (R ∪ {i, j})) :
    dot (mixedCoefficient (d.b i) (d.c i)) w = 0 ∧
      dot (mixedCoefficient (d.b i) (d.c j)) w = 0 := by
  classical
  let S := R ∪ {i, j}
  let P := labelKernel d.a S
  let H := labelKernel d.a R
  have hS6 : S.card = 6 := by
    rw [show S = R ∪ {i, j} from rfl, Finset.card_union_of_disjoint hDis, hR,
      Finset.card_pair hij]
  have hH : finrank F H = 4 := by
    have ha := finrank_labelSpan_eq_card d.a (fun J hJ => (hS J hJ).1)
      (S := R) (by omega)
    have hk := labelKernel_finrank d.a R
    change finrank F (labelKernel d.a R) = 4
    omega
  have hP : finrank F P = 2 := by
    have ha := (hS S hS6).1
    have hk := labelKernel_finrank d.a S
    change finrank F P + _ = _ at hk
    omega
  have hPH : P ≤ H := by
    intro v hv
    exact (mem_labelKernel _ _ _).mpr fun k hk =>
      (mem_labelKernel _ _ _).mp hv k (Finset.mem_union_left _ hk)
  have hActive {p : Vec 8 F} (hp : p ∈ P) : activeLabels d p ⊆ Sᶜ := by
    intro k hk
    exact Finset.mem_compl.mpr fun hkS =>
      (mem_activeLabels d p k).mp hk ((mem_labelKernel _ _ _).mp hp k hkS)
  have h12 : Sᶜ.card = 12 := by rw [Finset.card_compl, Fintype.card_fin, hS6]
  have hExact {p : Vec 8 F} (hp : p ∈ P) (hp0 : p ≠ 0) (hpN : zornNorm p = 0) :
      activeLabels d p = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le (hActive hp)
    rw [h12]
    exact twelve_active_of_no_short d hS hN hShort hp0 hpN
  have hAway {p : Vec 8 F} (hp : p ∈ P) (hp0 : p ≠ 0) (hpN : zornNorm p = 0)
      {k : Fin 18} (hk : k ∉ activeLabels d p) (hki : k ≠ i) (hkj : k ≠ j) : k ∈ R := by
    rw [hExact hp hp0 hpN, Finset.mem_compl, not_not] at hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hk
    · simp [hki, hkj] at hk
  have hNull (p : Vec 8 F) (hp : p ∈ P) (hp0 : p ≠ 0) (hpN : zornNorm p = 0) :
      dot (mixedCoefficient (d.b i) (d.c i)) p = 0 ∧
        dot (mixedCoefficient (d.b i) (d.c j)) p = 0 := by
    obtain ⟨m, hm, y, hy, z, hz, hpm, hpy, hpz, hyz⟩ :=
      tangent_directions_of_regular_four hH hReg (hPH hp) hp0
    obtain ⟨_, _, ht⟩ := field_tangent_mixed_test d hS hN hShort hp0 hpN
      (by rw [hExact hp hp0 hpN, h12]) i j hpy hpz hyz (fun k hk hki hkj => by
        have hkR := hAway hp hp0 hpN hk hki hkj
        exact ⟨(mem_labelKernel _ _ _).mp hy k hkR, (mem_labelKernel _ _ _).mp hz k hkR⟩)
    have h₁ := congrFun (ht ![1, 0]) 0
    have h₂ := congrFun (ht ![0, 1]) 0
    rw [dot_mixedCoefficient, dot_mixedCoefficient]
    constructor
    · change dotLinear (d.b i) (zorn (zornConjugate p) (d.c i)) = 0
      simpa [tangentPairRows, tangentPairColumns] using h₁
    · change dotLinear (d.b i) (zorn (zornConjugate p) (d.c j)) = 0
      simpa [tangentPairRows, tangentPairColumns] using h₂
  obtain ⟨p, hp, hp0, hpN⟩ := zorn_exists_null_of_finrank_ge_two P (by omega)
  by_cases hpw : zornPolar p w = 0
  · obtain ⟨m, hm, y, hy, z, hz, hpm, hpy, hpz, hyz⟩ :=
      tangent_directions_of_regular_four hH hReg (hPH hp) hp0
    rw [dot_mixedCoefficient, dot_mixedCoefficient]
    apply mixed_pair_at_tangent_direction d hS hN hShort hp0 hpN
      (by rw [hExact hp hp0 hpN, h12]) i j hpw hpm hpy hpz hyz
    · intro k hk
      apply (mem_labelKernel _ _ _).mp hw
      have h := hExact hp hp0 hpN
      rwa [h, Finset.mem_compl, not_not] at hk
    · intro k hk hki hkj
      have hkR := hAway hp hp0 hpN hk hki hkj
      exact ⟨(mem_labelKernel _ _ _).mp hm k hkR,
        (mem_labelKernel _ _ _).mp hy k hkR, (mem_labelKernel _ _ _).mp hz k hkR⟩
  · let t := zornNorm w / zornPolar p w
    let q := w - t • p
    have hq : q ∈ P := P.sub_mem hw (P.smul_mem _ hp)
    have hq0 : q ≠ 0 := by
      intro hz
      have h := sub_eq_zero.mp hz
      apply hpw
      rw [h, zornPolar_smul_right, zornPolar_alternating, mul_zero]
    have hqN : zornNorm q = 0 := by
      dsimp only [q]
      rw [sub_eq_add_neg, ← neg_smul]
      change zornNorm (w + (-t) • p) = 0
      rw [zornNorm_add, zornNorm_smul, hpN, mul_zero, add_zero,
        zornPolar_smul_right, zornPolar_symm w p]
      dsimp only [t]
      rw [neg_mul, div_mul_cancel₀ _ hpw, add_neg_cancel]
    have he : w = q + t • p := by dsimp [q]; abel
    obtain ⟨hp₁, hp₂⟩ := hNull p hp hp0 hpN
    obtain ⟨hq₁, hq₂⟩ := hNull q hq hq0 hqN
    have hzero (a : Vec 8 F) (ha : dot a p = 0) (hb : dot a q = 0) :
        dot a w = 0 := by
      change dotLinear a w = 0
      rw [he, map_add, map_smul]
      change dot a q + t * dot a p = 0
      rw [ha, hb, mul_zero, add_zero]
    exact ⟨hzero _ hp₁ hq₁, hzero _ hp₂ hq₂⟩

omit [CharP F 2] [IsAlgClosed F] in
private theorem mem_span_of_dot_zero_on_labelKernel
    (a : Fin 18 → Vec 8 F) (S : Finset (Fin 18)) (v : Vec 8 F)
    (h : ∀ x ∈ labelKernel a S, dot v x = 0) :
    v ∈ labelSpan (F := F) a S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := labelSpan (F := F) a S)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro f hf
  let x := (termCoordinateDual (F := F) (ι := Fin 8)).symm f
  have hx : dotLinear x = f := by
    rw [← term_coordinate_dual_eq_dot]
    exact LinearEquiv.apply_symm_apply termCoordinateDual f
  have hk : x ∈ labelKernel a S := by
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    rw [Submodule.mem_dualAnnihilator] at hf
    have hf' := hf _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [← hx] at hf'
    change dot x (a i) = 0 at hf'
    rwa [dot_comm']
  rw [← hx]
  change dot x v = 0
  rw [dot_comm']
  exact h x hk

theorem mixed_coefficients_of_no_short
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d) :
    ∀ i j, mixedCoefficient (d.b i) (d.c j) ∈ labelSpan (F := F) d.a {i, j} := by
  classical
  have hlocal (i j : Fin 18) (hij : i ≠ j) (k : Fin 18) (hk : k = i ∨ k = j) :
      mixedCoefficient (d.b i) (d.c k) ∈ labelSpan (F := F) d.a {i, j} := by
    let w := mixedCoefficient (d.b i) (d.c k)
    by_contra hw
    obtain ⟨R, hR, hDis, hReg, hAvoid⟩ := regular_deletion_avoiding d hS hN hShort i j w hw
    apply hAvoid
    apply mem_span_of_dot_zero_on_labelKernel
    intro x hx
    have h := mixed_pair_on_deleted_plane d hS hN hShort R hR hReg i j hij hDis hx
    rcases hk with rfl | rfl
    · exact h.1
    · exact h.2
  intro i j
  by_cases hij : i = j
  · subst j
    let v := mixedCoefficient (d.b i) (d.c i)
    let L := Submodule.span F {d.a i}
    have he : labelSpan (F := F) d.a {i, i} = L := by simp [labelSpan, L]
    rw [he]
    change v ∈ L
    by_contra hv
    have hdim : finrank F L ≤ 1 := by
      by_cases ha : d.a i = 0
      · rw [show L = Submodule.span F {d.a i} from rfl, ha, Submodule.span_zero_singleton,
          finrank_bot]
        decide
      · rw [show L = Submodule.span F {d.a i} from rfl, finrank_span_singleton ha]
    have hdim' := finrank_sup_singleton_le L v
    let x : Vec 8 F := Pi.single 0 1
    have hx : x ≠ 0 := by
      intro h
      have h' := congrFun h 0
      simp [x] at h'
    obtain ⟨j, hj, _⟩ := labels_outside_separate d hS hN hShort
      (L ⊔ Submodule.span F {v}) (by omega) x hx
    have hij : i ≠ j := by
      intro h
      subst j
      exact hj (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
    apply not_mem_sup_singleton hv hj
    have hs : labelSpan (F := F) d.a {i, j} = L ⊔ Submodule.span F {d.a j} := by
      rw [show ({i, j} : Finset (Fin 18)) = insert j {i} by ext l; simp [or_comm],
        labelSpan_insert]
      simp [labelSpan, L]
    rw [← hs]
    exact hlocal i j hij i (Or.inl rfl)
  · exact hlocal i j hij j (Or.inr rfl)

theorem zorn_noTenFlat_impossible_of_no_short
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d) : False :=
  mixed_coefficients_impossible d hS hN hShort (mixed_coefficients_of_no_short d hS hN hShort)

end SixWiseFlat
end OctonionRank
