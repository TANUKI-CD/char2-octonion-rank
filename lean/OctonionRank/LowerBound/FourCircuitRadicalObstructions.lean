import OctonionRank.LowerBound.FourCircuitRadicalThreshold

/-! Consequences of the radical rank counts. On thirteen local labels, a nonzero null input
orthogonal to a hyperbolic null pair cannot activate every label, and cannot leave exactly
one label inactive when that label carries a sparse opposing input. On twelve local labels in
a reducible frame at most nine labels are active at the radical input. -/

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Coordinate pairing with a scaled vector. -/
theorem four_circuit_dot_smul_right_comm (z v : Vec 8 F) (c : F) :
    dot z (c • v) = c * dot v z := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Field F] in
/-- The actual active set at an input whose local labels are prescribed. -/
theorem four_circuit_active_labels_eq [Field F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L E : Finset (Fin 18)) (x : Vec 8 F)
    (hOut : ∀ i ∉ L, dot (d.a i) x = 0) (hE : ∀ i ∈ L, dot (d.a i) x = 0 ↔ i ∈ E) :
    activeLabels d x = L \ E := by
  ext i
  rw [mem_activeLabels,Finset.mem_sdiff]
  constructor
  · intro hi
    have hiL : i ∈ L := by
      by_contra hn
      exact hi (hOut i hn)
    exact ⟨hiL,fun he => hi ((hE i hiL).mpr he)⟩
  · rintro ⟨hiL,hiE⟩ he
    exact hiE ((hE i hiL).mp he)

/-- Thirteen local labels cannot all be active at a nonzero null input orthogonal to a
hyperbolic null pair supported on them. -/
theorem four_circuit_thirteen_label_all_active_impossible [CharP F 2] [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 13)
    (x p q : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hxp : zornPolar x p = 0) (hxq : zornPolar x q = 0)
    (hOut : ∀ i ∉ L, dot (d.a i) x = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (hActive : ∀ i ∈ L, dot (d.a i) x ≠ 0) : False := by
  classical
  have hEmpty : (Finset.univ.filter fun i : L => dot (d.a i.1) x = 0) = ∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact hActive i.1 i.2
  obtain ⟨k,u,ell,hk,hu,hP,hB,hC⟩ := four_circuit_radical_rank_counts 5 d L hL x p q hx hx0
    hp0 hq0 hpq hxp hxq hOut (fun i hi he => (hActive i hi he).elim)
    (fun a b g f => by rw [hEmpty,Finset.sum_empty])
  have hAct : activeLabels d x = L \ ∅ :=
    four_circuit_active_labels_eq d L ∅ x (fun i hi => (hOut i hi).1)
      (fun i hi => ⟨fun he => (hActive i hi he).elim,fun he => absurd he (Finset.notMem_empty i)⟩)
  rw [hAct,Finset.sdiff_empty,hL] at hk
  omega

/-- Thirteen local labels cannot have exactly one label inactive at a nonzero null input
orthogonal to a hyperbolic null pair, when that label is nonzero on the pair and some second
or output input is supported among the local labels only on that label. -/
theorem four_circuit_thirteen_label_one_inactive_impossible [CharP F 2] [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 13)
    (x p q : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hxp : zornPolar x p = 0) (hxq : zornPolar x q = 0)
    (hOut : ∀ i ∉ L, dot (d.a i) x = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (j : Fin 18) (hjL : j ∈ L) (hjx : dot (d.a j) x = 0)
    (hjpq : dot (d.a j) p ≠ 0 ∨ dot (d.a j) q ≠ 0)
    (hOthers : ∀ i ∈ L, i ≠ j → dot (d.a i) x ≠ 0)
    (hSparse : (∃ y : Vec 8 F, (∀ t ∈ L, t ≠ j → dot (d.b t) y = 0) ∧ dot (d.b j) y ≠ 0) ∨
      (∃ z : Vec 8 F, (∀ t ∈ L, t ≠ j → dot (d.c t) z = 0) ∧ dot (d.c j) z ≠ 0)) : False := by
  classical
  let j' : L := ⟨j,hjL⟩
  have hFilter : (Finset.univ.filter fun i : L => dot (d.a i.1) x = 0) = {j'} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro he
      apply Subtype.ext
      by_contra hn
      exact hOthers i.1 i.2 hn he
    · rintro rfl
      exact hjx
  have hZeroProduct (g : (conicTermInput d L).range.dualAnnihilator)
      (f : (conicTermOutput d L).ker) : f.1 j' * g.1 (Pi.single j' 1) = 0 := by
    rcases hSparse with ⟨y,hy,hyj⟩ | ⟨z,hz,hzj⟩
    · have hImage : conicTermInput d L y = dot (d.b j) y • (Pi.single j' 1 : L → F) := by
        funext t
        change dot (d.b t.1) y = _
        by_cases ht : t = j'
        · subst ht
          simp [j']
        · have ht' : t.1 ≠ j := fun he => ht (Subtype.ext he)
          rw [hy t.1 t.2 ht']
          simp [ht]
      have hMem : (Pi.single j' 1 : L → F) ∈ (conicTermInput d L).range :=
        ⟨(dot (d.b j) y)⁻¹ • y,by rw [map_smul,hImage,smul_smul,inv_mul_cancel₀ hyj,one_smul]⟩
      have hg := (Submodule.mem_dualAnnihilator _).mp g.2 _ hMem
      rw [hg,mul_zero]
    · have hf : conicTermOutput d L f.1 = 0 := f.2
      rw [conicTermOutput_apply] at hf
      have hDot := congrArg (dotLinear z) hf
      rw [map_sum,map_zero] at hDot
      rw [Finset.sum_eq_single j'] at hDot
      · change dot z (f.1 j' • d.c j) = 0 at hDot
        have hd : dot z (f.1 j' • d.c j) = f.1 j' * dot (d.c j) z :=
          four_circuit_dot_smul_right_comm _ _ _
        rw [hd] at hDot
        rw [(mul_eq_zero.mp hDot).resolve_right hzj,zero_mul]
      · intro t _ ht
        have ht' : t.1 ≠ j := fun he => ht (Subtype.ext he)
        change dot z (f.1 t • d.c t.1) = 0
        have hd : dot z (f.1 t • d.c t.1) = f.1 t * dot (d.c t.1) z :=
          four_circuit_dot_smul_right_comm _ _ _
        rw [hd,hz t.1 t.2 ht',mul_zero]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
  have hInactive (i : Fin 18) (hi : i ∈ L) (he : dot (d.a i) x = 0) :
      dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 := by
    by_cases hij : i = j
    · exact hij ▸ hjpq
    · exact (hOthers i hi hij he).elim
  obtain ⟨k,u,ell,hk,hu,hP,hB,hC⟩ := four_circuit_radical_rank_counts 5 d L hL x p q hx hx0
    hp0 hq0 hpq hxp hxq hOut hInactive (fun a b g f => by
      rw [hFilter,Finset.sum_singleton,mul_assoc,hZeroProduct g f,mul_zero])
  have hAct : activeLabels d x = L \ {j} :=
    four_circuit_active_labels_eq d L {j} x (fun i hi => (hOut i hi).1) (fun i hi => by
      rw [Finset.mem_singleton]
      constructor
      · intro he
        by_contra hn
        exact hOthers i hi hn he
      · rintro rfl
        exact hjx)
  have hCard : (L \ {j}).card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hjL),hL,Finset.card_singleton]
  rw [hAct,hCard] at hk
  have hPos : 1 ≤ finrank F (labelKernel d.b (activeLabels d x)) ∨
      1 ≤ finrank F (labelKernel d.c (activeLabels d x)) := by
    rw [hAct]
    rcases hSparse with ⟨y,hy,hyj⟩ | ⟨z,hz,hzj⟩
    · left
      have hyK : y ∈ labelKernel d.b (L \ {j}) := (mem_labelKernel _ _ _).mpr fun t ht => by
        obtain ⟨htL,htj⟩ := Finset.mem_sdiff.mp ht
        exact hy t htL (fun he => htj (Finset.mem_singleton.mpr he))
      have hy0 : y ≠ 0 := fun he => hyj (by rw [he]; simp [dot])
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨y,hyK⟩,fun he => hy0 (congrArg Subtype.val he)⟩
    · right
      have hzK : z ∈ labelKernel d.c (L \ {j}) := (mem_labelKernel _ _ _).mpr fun t ht => by
        obtain ⟨htL,htj⟩ := Finset.mem_sdiff.mp ht
        exact hz t htL (fun he => htj (Finset.mem_singleton.mpr he))
      have hz0 : z ≠ 0 := fun he => hzj (by rw [he]; simp [dot])
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z,hzK⟩,fun he => hz0 (congrArg Subtype.val he)⟩
  omega

/-- On twelve local labels in a reducible hyperbolic frame `p,q,z`, with `z` the radical, at
most nine labels are active at `z`. This restates the reducible six-circuit threshold with the
label hypotheses of the frame as explicit premises. -/
theorem four_circuit_twelve_label_reducible_threshold [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 12)
    (p q z : Vec 8 F) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hZero : ∀ i ∉ L, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNotAll : ∀ i ∈ L, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    (hPure : ∀ i ∈ L, dot (d.a i) z = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0) :
    (activeLabels d z).card ≤ 9 := by
  classical
  have hpN : p ≠ 0 := fun he => by simp [he,zornPolar] at hpq
  have hqN : q ≠ 0 := fun he => by simp [he,zornPolar] at hpq
  have hSepP (s : F) : z ≠ s • p := by
    intro he
    rw [he,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqz
    exact hzN (by rw [he,hqz,zero_smul])
  have hSepQ (s : F) : z ≠ s • q := by
    intro he
    rw [he,zornPolar_smul_right,hpq,mul_one] at hpz
    exact hzN (by rw [he,hpz,zero_smul])
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  have hRegLocal (i : Fin 18) (hi : i ∉ L) : dot (d.a i) (p+q) = 0 := by
    change dotLinear (d.a i) (p+q) = 0
    rw [map_add,show dotLinear (d.a i) p = 0 from (hZero i hi).1,
      show dotLinear (d.a i) q = 0 from (hZero i hi).2.1,zero_add]
  obtain ⟨O,O',I,I',hO,hO',hI,hI',hOut,hIn⟩ := zorn_local_slice_frames d L hL (p+q) hReg hRegLocal
  obtain ⟨hPolar,hOrder⟩ := zorn_reducible_radical_schur_polarization d L hL O O' I I'
    hO hO' hI hI' hOut hIn p q z hpN hqN hzN hSepP hSepQ hp0 hq0 hz0 hpq hpz hqz hZero hNotAll hPure
  beta_reduce at hPolar hOrder
  have hAtZ (i : Fin 18) (hi : i ∉ L) : dot (d.a i) z = 0 := (hZero i hi).2.2
  obtain ⟨hLeft,hRight⟩ := zorn_radical_opposing_rank_bounds d L O I hOut hIn z hzN hz0 hAtZ
  have hK := four_circuit_local_inactive_card d L z hAtZ
  dsimp only at hK
  rw [hL] at hK
  have hLoss' := firstSlice_active_rank_lower d z
  rw [firstSlice_zorn_rank_at_null hzN hz0,inputRows_rank,outputColumns_rank] at hLoss'
  have hDimB := labelKernel_finrank d.b (activeLabels d z)
  have hDimC := labelKernel_finrank d.c (activeLabels d z)
  omega

end OctonionRank
