import OctonionRank.LowerBound.NonNullRestriction
import OctonionRank.LowerBound.PlaneRestriction
import OctonionRank.LowerBound.SingularThree

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {m n k r : ℕ}

/-- The labels active somewhere on the specified subspace. -/
noncomputable def subspaceSupport (v : Fin r → Vec m F) (W : Submodule F (Vec m F)) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => ∃ x ∈ W, dot (v i) x ≠ 0

theorem mem_subspaceSupport (v : Fin r → Vec m F) (W : Submodule F (Vec m F)) (i : Fin r) :
    i ∈ subspaceSupport v W ↔ ∃ x ∈ W, dot (v i) x ≠ 0 := by
  classical
  simp [subspaceSupport]

theorem subspaceSupport_mono (v : Fin r → Vec m F) {U V : Submodule F (Vec m F)}
    (h : U ≤ V) : subspaceSupport v U ⊆ subspaceSupport v V := by
  intro i hi
  obtain ⟨x, hx, hne⟩ := (mem_subspaceSupport v U i).mp hi
  exact (mem_subspaceSupport v V i).mpr ⟨x, h hx, hne⟩

theorem subspaceSupport_labelKernel_subset (v : Fin r → Vec m F) (S : Finset (Fin r)) :
    subspaceSupport v (labelKernel v S) ⊆ Finset.univ \ S := by
  intro i hi
  obtain ⟨x, hx, hn⟩ := (mem_subspaceSupport _ _ _).mp hi
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hn ((mem_labelKernel _ _ _).mp hx i h)⟩

theorem killedTerms_compl_subspaceSupport {p : ℕ} {T : Tensor m n k F}
    (d : Decomposition T r) (A : Matrix (Fin m) (Fin p) F) :
    killedTerms d A = Finset.univ \ subspaceSupport d.a A.mulVecLin.range := by
  classical
  ext i
  simp only [killedTerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    mem_subspaceSupport]
  push Not
  change (∀ j, dotLinear (d.a i) (A.col j) = 0) ↔ _
  constructor
  · rintro h _ ⟨x, rfl⟩
    change dotLinear (d.a i) (A.mulVec x) = 0
    rw [Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, map_sum, map_smul]
    apply Finset.sum_eq_zero
    intro j _
    change x j • dotLinear (d.a i) (A.col j) = 0
    rw [h j, smul_zero]
  · intro h j
    exact h (A.col j) ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩

theorem restriction_rank_le_subspaceSupport {p : ℕ} {T : Tensor m n k F}
    (d : Decomposition T r) (A : Matrix (Fin m) (Fin p) F) :
    tensorRank (restrictTensor T A) ≤ (subspaceSupport d.a A.mulVecLin.range).card := by
  classical
  have h := restriction_kills_terms d A
  rw [killedTerms_compl_subspaceSupport, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin] at h
  have hcard : (subspaceSupport d.a A.mulVecLin.range).card ≤ r := by
    simpa using Finset.card_le_card (Finset.subset_univ (subspaceSupport d.a A.mulVecLin.range))
  omega

theorem exists_basis_columns (W : Submodule F (Vec m F)) {p : ℕ} (h : finrank F W = p) :
    ∃ A : Matrix (Fin m) (Fin p) F, A.mulVecLin.range = W ∧ Function.Injective A.mulVecLin := by
  let B := Module.finBasisOfFinrankEq F W h
  let f : Vec p F →ₗ[F] Vec m F := W.subtype.comp B.equivFun.symm.toLinearMap
  let A := LinearMap.toMatrix' f
  have hA : A.mulVecLin = f := Matrix.toLin'_toMatrix' f
  refine ⟨A, ?_, ?_⟩ <;> rw [hA]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (B.equivFun.symm y).2
    · intro hx
      exact ⟨B.equivFun ⟨x, hx⟩, congrArg Subtype.val (B.equivFun.symm_apply_apply ⟨x, hx⟩)⟩
  · exact Subtype.val_injective.comp B.equivFun.symm.injective

theorem exists_pencil_input_realizing_support [Infinite F]
    (a : Fin r → Vec m F) (W : Submodule F (Vec m F)) (hW : finrank F W = 2) :
    ∃ x ∈ W, activeVectorLabels a x = subspaceSupport a W := by
  classical
  obtain ⟨A, hA, _⟩ := exists_basis_columns W hW
  let U := subspaceSupport a W
  let c (i : U) := dot (a i.1) (A.col 0)
  let b (i : U) := dot (a i.1) (A.col 1)
  have hMul (y : Vec 2 F) : A.mulVec y = y 0 • A.col 0 + y 1 • A.col 1 := by
    rw [Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Fin.sum_univ_two]
    rfl
  have hNonzero (i : U) : c i ≠ 0 ∨ b i ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx, hn⟩ := (mem_subspaceSupport _ _ _).mp i.2
    rw [← hA] at hx
    obtain ⟨y, rfl⟩ := hx
    apply hn
    change dotLinear (a i.1) (A.mulVec y) = 0
    rw [hMul, map_add, map_smul, map_smul]
    change y 0 • c i + y 1 • b i = 0
    simp [h.1, h.2]
  obtain ⟨t, ht⟩ := affine_family_avoid_zeros c b hNonzero
  let x := A.mulVec ![1,t]
  have hx : x ∈ W := by rw [← hA]; exact ⟨![1,t], rfl⟩
  refine ⟨x, hx, Finset.Subset.antisymm ?_ ?_⟩
  · intro i hi
    exact (mem_subspaceSupport _ _ _).mpr ⟨x,hx,(mem_activeVectorLabels _ _ _).mp hi⟩
  · intro i hi
    apply (mem_activeVectorLabels _ _ _).mpr
    change dotLinear (a i) (A.mulVec ![1,t]) ≠ 0
    rw [hMul, map_add, map_smul, map_smul]
    change 1 • c ⟨i, hi⟩ + t • b ⟨i, hi⟩ ≠ 0
    simpa [mul_comm] using ht ⟨i, hi⟩

theorem zorn_two_subspace_support_lower [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hd : 2 ≤ finrank F W) :
    8 ≤ (subspaceSupport d.a W).card := by
  obtain ⟨A, hA, _⟩ := exists_basis_columns W rfl
  rw [← hA] at hd ⊢
  exact (zorn_two_restriction_lower A hd).trans (restriction_rank_le_subspaceSupport d A)

theorem zorn_singular_three_subspace_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hd : finrank F W = 3) (hW : TotallySingular W) :
    11 ≤ (subspaceSupport d.a W).card := by
  obtain ⟨A, hA, _⟩ := exists_basis_columns W hd
  rw [← hA] at hd hW ⊢
  exact (zorn_singular_three_restriction_lower A (fun x => hW _ ⟨x, rfl⟩) hd).trans
    (restriction_rank_le_subspaceSupport d A)

theorem zorn_singular_four_subspace_support_lower [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hd : finrank F W = 4) (hW : TotallySingular W) :
    13 ≤ (subspaceSupport d.a W).card := by
  obtain ⟨A, hA, _⟩ := exists_basis_columns W hd
  rw [← hA] at hd hW ⊢
  exact (zorn_singular_four_restriction_lower A (fun x => hW _ ⟨x, rfl⟩) hd).trans
    (restriction_rank_le_subspaceSupport d A)

theorem zorn_nonnul_subspace_support_lower [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hd : 3 ≤ finrank F W)
    (x : Vec 8 F) (hx : x ∈ W) (hn : zornNorm x ≠ 0) :
    finrank F W + 9 ≤ (subspaceSupport d.a W).card := by
  obtain ⟨A, hA, hInj⟩ := exists_basis_columns W rfl
  obtain ⟨y, hy⟩ : x ∈ A.mulVecLin.range := by rwa [hA]
  have hyq : zornNorm (A.mulVec y) ≠ 0 := by
    rw [← Matrix.mulVecLin_apply, hy]
    exact hn
  have h := (zorn_nonnul_injective_restriction_lower _ A hInj hd y hyq).trans
    (restriction_rank_le_subspaceSupport d A)
  rwa [hA] at h

theorem zorn_pair_active_card_lower [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x y : Vec 8 F}
    (hx : x ≠ 0) (hy : ∀ s : F, y ≠ s • x) :
    8 ≤ (activeLabels d x ∪ activeLabels d y).card := by
  classical
  let A := zornTangentColumns y x
  have hCol : A.col = ![y, x] := by
    funext j i
    fin_cases j <;> rfl
  have hInd : LinearIndependent F A.col := by
    rw [hCol, linearIndependent_fin2]
    exact ⟨hx, fun s h => hy s h.symm⟩
  have hDim : 2 ≤ finrank F A.mulVecLin.range := by
    rw [Matrix.range_mulVecLin, finrank_span_eq_card hInd, Fintype.card_fin]
  have hSub : subspaceSupport d.a A.mulVecLin.range ⊆ activeLabels d x ∪ activeLabels d y := by
    intro i hi
    by_contra! hn
    have hz := (mem_subspaceSupport _ _ _).mp hi
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hz
    rw [Finset.mem_union, not_or, mem_activeLabels, mem_activeLabels, not_not, not_not] at hn
    apply hp
    change dotLinear (d.a i) (A.mulVec p) = 0
    rw [nullPlaneColumns_mulVec, map_add, map_smul, map_smul]
    change p 0 • dot (d.a i) y + p 1 • dot (d.a i) x = 0
    simp [hn.1, hn.2]
  exact ((zorn_two_restriction_lower A hDim).trans (restriction_rank_le_subspaceSupport d A)).trans
    (Finset.card_le_card hSub)

theorem zorn_short_pair_disjoint [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x y : Vec 8 F}
    (hx : x ≠ 0) (hy : ∀ s : F, y ≠ s • x)
    (hs : (activeLabels d x).card = 4) (ht : (activeLabels d y).card = 4) :
    Disjoint (activeLabels d x) (activeLabels d y) := by
  classical
  have h := zorn_pair_active_card_lower d hx hy
  have hUnion := Finset.card_union_add_card_inter (activeLabels d x) (activeLabels d y)
  have hZero : (activeLabels d x ∩ activeLabels d y).card = 0 := by omega
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  exact hZero

theorem zorn_four_short_supports_need_sixteen [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x : Fin 4 → Vec 8 F) (hx : ∀ i, x i ≠ 0)
    (hDist : ∀ i j, i ≠ j → ∀ s : F, x j ≠ s • x i)
    (hFour : ∀ i, (activeLabels d (x i)).card = 4)
    (A : Finset (Fin r)) (hA : ∀ i, activeLabels d (x i) ⊆ A) :
    16 ≤ A.card := by
  classical
  let S (i : Fin 4) := activeLabels d (x i)
  have hDis : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S :=
    fun i _ j _ hij => zorn_short_pair_disjoint d (hx i) (hDist i j hij) (hFour i) (hFour j)
  have hUnion : Finset.univ.biUnion S ⊆ A := by
    intro k hk
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hk
    exact hA i hi
  have h := Finset.card_le_card hUnion
  rw [Finset.card_biUnion hDis] at h
  simpa [S,hFour] using h

end OctonionRank
