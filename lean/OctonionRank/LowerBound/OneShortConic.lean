import OctonionRank.LowerBound.ActualSpinBridge
import OctonionRank.LowerBound.SpinCompanion

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem spin_short_group_contribution_at_arbitrary_input
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (p : Vec 8 F) (a : Fin 4 ≃ activeLabels d p) (U : Vec 4 F ≃ₗ[F] Vec 4 F)
    (hUC : ∀ i : Fin 4, f.symm (d.c (a i).1) = (U (Pi.single i 1),0))
    (hUB : ∀ i u v, dot (d.a (a i).1) p * dot (d.b (a i).1) (e (u,v)) = U.symm u i)
    (x : Vec 8 F) (u v : Vec 4 F) :
    let α : Vec 4 F := fun i => dot (d.a (a i).1) x / dot (d.a (a i).1) p
    spinGroupContribution d e f a x (u,v) = (spinBasisScaling U α u,0) := by
  let α : Vec 4 F := fun i => dot (d.a (a i).1) x / dot (d.a (a i).1) p
  change spinGroupContribution d e f a x (u,v) = (spinBasisScaling U α u,0)
  unfold spinGroupContribution
  rw [spinBasisScaling_eq_sum]
  apply Prod.ext
  · change (∑ i, (dot (d.a (a i).1) x * dot (d.b (a i).1) (e (u,v))) •
        f.symm (d.c (a i).1)).1 = _
    rw [Prod.fst_sum,Prod.fst]
    apply Finset.sum_congr rfl
    intro i _
    rw [hUC i,Prod.smul_mk,← hUB i u v]
    dsimp only [α,Prod.fst]
    rw [spin_group_normalize_weight _ _ _ ((mem_activeLabels _ _ _).mp (a i).2)]
  · simp [Prod.snd_sum,hUC,Prod.smul_mk]

theorem conic_spin_group_slices
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (P J : Finset (Fin 18)) (hDis : Disjoint P J)
    (x : Vec 8 F) (hActive : activeLabels d x ⊆ P ∪ J) (u : Vec 4 F × Vec 4 F) :
    (∑ i ∈ P, (dot (d.a i) x * dot (d.b i) (e u)) • f.symm (d.c i)) +
      f.symm ((conicTermOutput d J) (termDiagonal (fun i : J => dot (d.a i.1) x)
        ((conicTermInput d J) (e u)))) = f.symm (zorn x (e u)) := by
  have h := spin_term_sum_on_active d e f x u (P ∪ J) hActive
  rw [Finset.sum_coe_sort (P ∪ J)
      (fun i => (dot (d.a i) x * dot (d.b i) (e u)) • f.symm (d.c i)), Finset.sum_union hDis] at h
  rw [conicTermOutput_apply,map_sum]
  simp only [map_smul]
  change _ + (∑ i : J, (dot (d.a i.1) x * dot (d.b i.1) (e u)) • f.symm (d.c i.1)) = _
  rw [Finset.sum_coe_sort J (fun i => (dot (d.a i) x * dot (d.b i) (e u)) • f.symm (d.c i))]
  exact h

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_one_short_companion_data
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) :
    let P := activeLabels d p
    let J := (Finset.univ \ E) \ P
    ∃ (_e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
      (U : Vec 4 F ≃ₗ[F] Vec 4 F) (a : Fin 4 ≃ P)
      (c : (J → F) ≃ₗ[F] (Vec 4 F × Vec 4 F)),
      let X : Vec 4 F := fun i => dot (d.a (a i).1) z / dot (d.a (a i).1) p
      let Y : Vec 4 F := fun i => dot (d.a (a i).1) q / dot (d.a (a i).1) p
      c.toLinearMap = f.symm.toLinearMap.comp (conicTermOutput d J) ∧
      (∀ i : J, dot (d.a i.1) z ≠ 0) ∧
      ∀ u, spinCompanion (spinBasisScaling U X) (spinBasisScaling U Y) (c u) =
        c (fun i => (dot (d.a i.1) q / dot (d.a i.1) z) * u i) := by
  classical
  dsimp only
  let P := activeLabels d p
  let L := Finset.univ \ E
  let J := L \ P
  let a : Fin 4 ≃ P := (Finset.equivFinOfCardEq hP).symm
  have hPsub : P ⊆ L := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hEzero i he).1⟩
  have hPJ : P ∪ J = L := by
    ext i
    rw [Finset.mem_union]
    change i ∈ P ∨ i ∈ L \ P ↔ i ∈ L
    rw [Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hp => hPsub hp) And.left,
      fun h => if hp : i ∈ P then Or.inl hp else Or.inr ⟨h,hp⟩⟩
  have hDis : Disjoint P J := Finset.disjoint_left.mpr
    (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hJ : Fintype.card J = 8 := by
    change Fintype.card ↥(L \ P) = 8
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset hPsub,hP]
    change (Finset.univ \ E).card - 4 = 8
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hAct (x : Vec 8 F) (hX : ∀ i ∈ E, dot (d.a i) x = 0) : activeLabels d x ⊆ P ∪ J := by
    rw [hPJ]
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hX i he)⟩
  obtain ⟨e,f,hSpin⟩ := zorn_spinpencil p q z hp hq hpq hpz hqz hz
  have hSpinP (u v : Vec 4 F) : f.symm (zorn p (e (u,v))) = (u,0) := by
    have h : zorn p (e (u,v)) = f (u,0) := by simpa using hSpin 1 0 0 u v
    rw [h,f.symm_apply_apply]
  obtain ⟨U,hUC,hUB⟩ := spin_group_resolved_factors d e f p a hSpinP
  let X : Vec 4 F := fun i => dot (d.a (a i).1) z / dot (d.a (a i).1) p
  let Y : Vec 4 F := fun i => dot (d.a (a i).1) q / dot (d.a (a i).1) p
  let B := (conicTermInput d J).comp e.toLinearMap
  let C := f.symm.toLinearMap.comp (conicTermOutput d J)
  have hA (x : Vec 8 F) (hX : ∀ i ∈ E, dot (d.a i) x = 0) (u v : Vec 4 F) :
      (spinBasisScaling U (fun i => dot (d.a (a i).1) x / dot (d.a (a i).1) p) u,0) +
        C (termDiagonal (fun i : J => dot (d.a i.1) x) (B (u,v))) = f.symm (zorn x (e (u,v))) := by
    have h := conic_spin_group_slices d e f P J hDis x (hAct x hX) (u,v)
    rw [← spinGroupContribution_eq_sum d e f a,spin_short_group_contribution_at_arbitrary_input
      d e f p a U hUC hUB] at h
    exact h
  let r : J → F := fun i => dot (d.a i.1) z
  let t : J → F := fun i => dot (d.a i.1) q
  have hH : C.comp ((termDiagonal r).comp B) = (spinOneShortRadical (spinBasisScaling U X)).toLinearMap := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    have h := hA z (fun i hi => (hEzero i hi).2.2) u v
    have hZ : zorn z (e (u,v)) = f (v,u) := by simpa using hSpin 0 0 1 u v
    rw [hZ,f.symm_apply_apply] at h
    have he := congrArg (fun w : Vec 4 F × Vec 4 F => w + (spinBasisScaling U X u,0)) h
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hC₁ := congrArg Prod.fst he
    have hC₂ := congrArg Prod.snd he
    change (spinBasisScaling U X u + (C (termDiagonal r (B (u,v)))).1) +
      spinBasisScaling U X u = v + spinBasisScaling U X u at hC₁
    rw [add_comm (spinBasisScaling U X u),add_assoc,← two_smul F,hTwo,zero_smul,add_zero,
      add_comm v] at hC₁
    change C (termDiagonal r (B (u,v))) = (spinBasisScaling U X u + v,u)
    refine Prod.ext hC₁ ?_
    change (C (termDiagonal r (B (u,v)))).2 = u
    simpa using hC₂
  have hM : C.comp ((termDiagonal t).comp B) = spinOneShortOpposite (spinBasisScaling U Y) := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    have h := hA q (fun i hi => (hEzero i hi).2.1) u v
    have hQ : zorn q (e (u,v)) = f (0,v) := by simpa using hSpin 0 1 0 u v
    rw [hQ,f.symm_apply_apply] at h
    have hC₁ := congrArg Prod.fst h
    have hC₂ := congrArg Prod.snd h
    change spinBasisScaling U Y u + (C (termDiagonal t (B (u,v)))).1 = 0 at hC₁
    have hx := eq_neg_of_add_eq_zero_left hC₁
    have hn (w : Vec 4 F) : -w = w := by
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      exact (eq_neg_of_add_eq_zero_left (by rw [← two_smul F w,hTwo,zero_smul])).symm
    rw [hn] at hx
    change C (termDiagonal t (B (u,v))) = (spinBasisScaling U Y u,v)
    refine Prod.ext hx.symm ?_
    change (C (termDiagonal t (B (u,v)))).2 = v
    simpa using hC₂
  obtain ⟨c,hc,hr,he⟩ := spin_one_short_companion_conjugate_diagonal hJ
    (spinBasisScaling U X) (spinBasisScaling U Y) B C r t hH hM
  exact ⟨e,f,U,a,c,hc,hr,he⟩

theorem zorn_one_short_finite_root_color_counts [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) (t : F) :
    let P := activeLabels d p
    let J := (Finset.univ \ E) \ P
    let T (i : Fin 18) := dot (d.a i) (zornConicParameter p q z (some t)) = 0
    (P.filter T).card = (J.filter T).card ∧
      (conicZeroLabels d E p q z (some t)).card = 2 * (P.filter T).card := by
  classical
  dsimp only
  let P := activeLabels d p
  let L := Finset.univ \ E
  let J := L \ P
  let Z := conicZeroLabels d E p q z (some t)
  let x := zornConicParameter p q z (some t)
  let T (i : Fin 18) := dot (d.a i) x = 0
  let P' := P.filter T
  let J' := J.filter T
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  obtain ⟨_,_,U,a,c,_,hr,hComp⟩ :=
    zorn_one_short_companion_data d p q z hp hq hpq hpz hqz hz E hE hEzero hP
  let X : Vec 4 F := fun i => dot (d.a (a i).1) z / dot (d.a (a i).1) p
  let Y : Vec 4 F := fun i => dot (d.a (a i).1) q / dot (d.a (a i).1) p
  let ρ : J → F := fun i => dot (d.a i.1) q / dot (d.a i.1) z
  let A := Finset.univ.filter fun i => t ^ 2 + X i * t + Y i = 0
  let B := Finset.univ.filter fun i : J => ρ i = t
  have hPsub : P ⊆ L := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels _ _ _).mp hi (hEzero i he).1⟩
  have hZ : Z.map j = P' ∪ J' := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
      have h0 : T k.1 := (mem_conicZeroLabels d E p q z _ k).mp hk
      by_cases hp' : k.1 ∈ P
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp',h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨k.2,hp'⟩,h0⟩)
    · intro h
      have he : i ∈ L ∧ T i := by
        rcases Finset.mem_union.mp h with hi | hi
        · exact ⟨hPsub (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
        · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩
      exact Finset.mem_map.mpr ⟨⟨i,he.1⟩,(mem_conicZeroLabels d E p q z _ _).mpr he.2,rfl⟩
  have hA (i : Fin 4) : T (a i).1 ↔ t ^ 2 + X i * t + Y i = 0 := by
    have hi := (mem_activeLabels _ _ _).mp (a i).2
    unfold T x
    rw [dot_conic_parameter_some]
    have he : dot (d.a (a i).1) p * t ^ 2 + dot (d.a (a i).1) q + dot (d.a (a i).1) z * t =
        dot (d.a (a i).1) p * (t ^ 2 + X i * t + Y i) := by
      dsimp only [X,Y]
      field_simp [hi]
      ring
    rw [he,mul_eq_zero,or_iff_right hi]
  have hB (i : J) : T i.1 ↔ ρ i = t := by
    have he := (Finset.mem_sdiff.mp i.2).2
    have hp0 : dot (d.a i.1) p = 0 := by simpa only [P,mem_activeLabels,not_not] using he
    have hn (u : F) : -u = u := by
      have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      exact (eq_neg_of_add_eq_zero_left (by rw [← two_mul,hTwo,zero_mul])).symm
    unfold T x ρ
    rw [dot_conic_parameter_some,hp0,zero_mul,zero_add,add_eq_zero_iff_eq_neg,hn,
      div_eq_iff (hr i),mul_comm t]
  have hAP : P'.card = A.card := by
    rw [card_filter_equiv_label_group a T]
    congr 1
    ext i
    simp [hA,A]
  have hBJ : J'.card = B.card := by
    rw [card_filter_equiv_label_group (Equiv.refl J) T]
    congr 1
    ext i
    simp [hB,B]
  have hDisc : Disjoint P' J' := Finset.disjoint_left.mpr (fun i hi hi' =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi').1).2 (Finset.mem_filter.mp hi).1)
  have hComp' : ∀ u, spinCompanion (spinBasisScaling U X) (spinBasisScaling U Y) (c u) =
      c (fun i => ρ i * u i) := hComp
  have hEig := finrank_eigenspace_of_conjugate_diagonal c _ ρ hComp' t
  rw [spin_companion_eigenspace_finrank U X Y t] at hEig
  change A.card = B.card at hEig
  change P'.card = J'.card ∧ Z.card = 2 * P'.card
  constructor
  · rw [hAP,hBJ,hEig]
  · rw [← Finset.card_map j,hZ,Finset.card_union_of_disjoint hDisc,hAP,hBJ,← hEig,two_mul]

theorem zorn_one_short_finite_root_even
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4) (t : F) :
    ∃ n : ℕ, (conicZeroLabels d E p q z (some t)).card = 2 * n := by
  classical
  exact ⟨_,(zorn_one_short_finite_root_color_counts d p q z hp hq hpq hpz hqz hz E hE
    hEzero hP t).2⟩

end OctonionRank
