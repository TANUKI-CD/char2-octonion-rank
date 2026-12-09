import OctonionRank.LowerBound.SmoothConicRootData
import OctonionRank.Reductions.Capacity

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem dot_conic_parameter_some (a p q z : Vec 8 F) (t : F) :
    dot a (zornConicParameter p q z (some t)) = dot a p * t ^ 2 + dot a q + dot a z * t := by
  change dotLinear a (t ^ 2 • p + q + t • z) = _
  rw [map_add,map_add,map_smul,map_smul]
  change t^2 * dot a p + dot a q + t * dot a z = _
  ring

theorem zorn_conic_local_label_nonzero_on_radical
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (i : Fin 18) (hi : i ∉ E) : dot (d.a i) z ≠ 0 := by
  classical
  intro hTang
  have hRoot : ∃ τ : Option F, dot (d.a i) (zornConicParameter p q z τ) = 0 := by
    by_cases h0 : dot (d.a i) p = 0
    · exact ⟨none,h0⟩
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
      (-dot (d.a i) q / dot (d.a i) p) (n := 2) (by decide)
    refine ⟨some t, ?_⟩
    rw [dot_conic_parameter_some, hTang, ht, zero_mul, add_zero, mul_div_cancel₀ _ h0, neg_add_cancel]
  obtain ⟨τ,hτ⟩ := hRoot
  let u := zornConicParameter p q z τ
  obtain ⟨hu,hun,huz⟩ := (zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz).1 τ
  have hzu : zornPolar z u = 0 := (zornPolar_symm z u).trans huz
  let A := zornTangentColumns z u
  have hRank := zorn_tangent_pair_restriction_lower
    (show zornNorm z ≠ 0 by simp [hz]) hu hun hzu
  have hCol0 : ∀ k ∈ insert i E, dot (d.a k) z = 0 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hTang
    · exact (hEzero k hk).2.2
  have hCol1 : ∀ k ∈ insert i E, dot (d.a k) u = 0 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hτ
    · obtain ⟨h1,h2,h3⟩ := hEzero k hk
      change dot (d.a k) (zornConicParameter p q z τ) = 0
      cases τ with
      | none => exact h1
      | some t => rw [dot_conic_parameter_some,h1,h2,h3]; simp
  have hKill : insert i E ⊆ killedTerms d A := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    change dot (d.a k) (A.col j) = 0
    fin_cases j
    · exact hCol0 k hk
    · exact hCol1 k hk
  have hCard := Finset.card_le_card hKill
  rw [Finset.card_insert_of_notMem hi, hE] at hCard
  have h := capacity_inequality d A 12 hRank
  omega

theorem conic_linear_form_has_two_roots (a b c : F) (hc : c ≠ 0) :
    ∃ R : Finset (Option F), R.card = 2 ∧ ∀ τ,
      τ ∈ R ↔ (match τ with | none => a | some t => a * t^2 + b + c*t) = 0 := by
  classical
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hNeg (s : F) : -s = s := by
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← two_mul,hTwo,zero_mul]
  by_cases ha : a = 0
  · let r := b / c
    refine ⟨{none,some r}, by simp, ?_⟩
    intro τ
    cases τ with
    | none => simp [ha]
    | some t =>
      simp only [Finset.mem_insert, Option.some_ne_none, Finset.mem_singleton, false_or,
        Option.some.injEq, ha, zero_mul, zero_add]
      rw [add_comm, add_eq_zero_iff_eq_neg, hNeg, eq_div_iff hc, mul_comm t c]
  · let P := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C b
    have hPCoeff : P.coeff 2 = a := by
      simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hP : P.degree ≠ 0 := by
      intro h
      have he := P.coeff_eq_zero_of_degree_lt (show P.degree < 2 by rw [h]; decide)
      exact ha (hPCoeff.symm.trans he)
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_root P hP
    have hr' : a * r^2 + b + c*r = 0 := by
      simpa [Polynomial.IsRoot,P,add_comm,add_left_comm] using hr
    let δ := c/a
    have hδ : δ ≠ 0 := div_ne_zero hc ha
    have hne : r ≠ r + δ := by
      intro h
      apply hδ
      apply add_left_cancel (a := r)
      simpa using h.symm
    refine ⟨{some r,some (r+δ)}, by simp [hne], ?_⟩
    intro τ
    cases τ with
    | none => simp [ha]
    | some t =>
      have hFactor : a * t^2 + b + c*t = (t-r) * (a*(t-r)+c) := by
        calc
          a*t^2 + b + c*t =
              (a*r^2 + b + c*r) + (t-r)*(a*(t-r)+c) + (2:F)*a*r*(t-r) := by ring
          _ = _ := by rw [hr',hTwo]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
      rw [hFactor, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, hNeg]
      have hEq : a * (t-r) = c ↔ t = r+δ := by
        rw [mul_comm, ← eq_div_iff ha, sub_eq_iff_eq_add, add_comm]
      rw [hEq]

theorem zorn_conic_local_roots_finite
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0) :
    ∃ R : Finset (Option F), (∀ i : ↥(Finset.univ \ E),
      (Finset.univ.filter fun v : R => i ∈ conicZeroLabels d E p q z v.1).card = 2) ∧
      ∀ v, v ∈ R ↔ (conicZeroLabels d E p q z v).Nonempty := by
  classical
  let L := Finset.univ \ E
  have hR (i : L) : ∃ R : Finset (Option F), R.card = 2 ∧
      ∀ t, t ∈ R ↔ i ∈ conicZeroLabels d E p q z t := by
    have hz0 := zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE
      hEzero i.1 (Finset.mem_sdiff.mp i.2).2
    obtain ⟨R,hCard,hEq⟩ :=
      conic_linear_form_has_two_roots (dot (d.a i.1) p) (dot (d.a i.1) q) (dot (d.a i.1) z) hz0
    refine ⟨R,hCard,fun t => ?_⟩
    rw [hEq,mem_conicZeroLabels]
    cases t with
    | none => rfl
    | some t => rw [dot_conic_parameter_some]
  choose R hCard hEq using hR
  let U := Finset.univ.biUnion R
  let j : U ↪ Option F := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨U,fun i => ?_, ?_⟩
  · have he : (Finset.univ.filter fun v : U => i ∈ conicZeroLabels d E p q z v.1).map j = R i := by
      ext t
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
        exact (hEq i v.1).mpr (Finset.mem_filter.mp hv).2
      · intro h
        have ht : t ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
        refine Finset.mem_map.mpr ⟨⟨t,ht⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hEq i t).mp h⟩
    rw [← hCard i, ← he, Finset.card_map]
  · intro t
    constructor
    · intro ht
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
      exact ⟨i,(hEq i t).mp hi⟩
    · rintro ⟨i,hi⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(hEq i t).mpr hi⟩

end OctonionRank
