import OctonionRank.LowerBound.EssentialLabels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OctonionRank

open Module

variable {F V Z ι : Type*} [Field F] [DecidableEq ι]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup Z] [Module F Z]

omit [DecidableEq ι] [Module.Finite F V] in
theorem map_labelSpan (g : V →ₗ[F] Z) (u : ι → V) (A : Finset ι) :
    (labelSpan (F := F) u A).map g = labelSpan (F := F) (fun i => g (u i)) A := by
  rw [labelSpan, Submodule.map_span, Set.image_image]
  rfl

omit [DecidableEq ι] in
theorem labelSpan_map_finrank_le (g : V →ₗ[F] Z) (u : ι → V) (A : Finset ι) :
    finrank F (labelSpan (F := F) (fun i => g (u i)) A) ≤
      finrank F (labelSpan (F := F) u A) := by
  rw [← map_labelSpan]
  exact Submodule.finrank_map_le _ _

/-- Two independent projected rows cannot occur in the image of a
one-dimensional span. -/
theorem gale_projection_overlap
    (u : ι → V) (A B : Finset ι)
    (hPairs : ∀ i j, i ∉ B → j ∉ B → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F) (fun a => (labelSpan (F := F) u B).mkQ (u a)) {i,j}))
    (hSmall : finrank F ((labelSpan (F := F) u A).map (labelSpan (F := F) u B).mkQ) ≤ 1) :
    A.card ≤ (A ∩ B).card + 1 := by
  by_contra! hn
  have hCard : 1 < (A \ B).card := by rw [Finset.card_sdiff, Finset.inter_comm]; omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hCard
  obtain ⟨hiA,hiB⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hjA,hjB⟩ := Finset.mem_sdiff.mp hj
  have h2 := hPairs i j hiB hjB hij
  have hSub : ({i,j} : Finset ι) ⊆ A := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hiA
    · rwa [Finset.mem_singleton.mp hk]
  rw [map_labelSpan] at hSmall
  have h := Submodule.finrank_mono (labelSpan_mono (F := F)
    (fun a => (labelSpan (F := F) u B).mkQ (u a)) hSub)
  omega

theorem gale_rank_one_overlap
    (u : ι → V) (A B : Finset ι)
    (hPairs : ∀ i j, i ∉ B → j ∉ B → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F) (fun a => (labelSpan (F := F) u B).mkQ (u a)) {i,j}))
    (hA : finrank F (labelSpan (F := F) u A) ≤ 1) :
    A.card ≤ (A ∩ B).card + 1 := by
  apply gale_projection_overlap u A B hPairs
  rw [map_labelSpan]
  exact (labelSpan_map_finrank_le _ _ _).trans hA

/-- One shared nonzero row lowers the rank of the projection of a
two-dimensional row span to at most one. -/
theorem gale_rank_two_shared_row_overlap
    (u : ι → V) (A B : Finset ι)
    (hPairs : ∀ i j, i ∉ B → j ∉ B → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F) (fun a => (labelSpan (F := F) u B).mkQ (u a)) {i,j}))
    (hA : finrank F (labelSpan (F := F) u A) ≤ 2)
    (i : ι) (hi : i ∈ A ∩ B) (hNonzero : u i ≠ 0) :
    A.card ≤ (A ∩ B).card + 1 := by
  let W := labelSpan (F := F) u A
  let K := labelSpan (F := F) u B
  let f := K.mkQ.domRestrict W
  have huK : u i ∈ K := Submodule.subset_span ⟨i,(Finset.mem_inter.mp hi).2,rfl⟩
  let v : W := ⟨u i,Submodule.subset_span ⟨i,(Finset.mem_inter.mp hi).1,rfl⟩⟩
  have hKer : f.ker ≠ ⊥ := by
    intro h
    have hv : v ∈ f.ker := by
      change K.mkQ (u i) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact huK
    rw [h, Submodule.mem_bot] at hv
    exact hNonzero (congrArg Subtype.val hv)
  have hPos : 1 ≤ finrank F f.ker := by
    by_contra! h
    exact hKer (Submodule.finrank_eq_zero.mp (by omega))
  have hDim := f.finrank_range_add_finrank_ker
  have hR : f.range = W.map K.mkQ := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2,hx⟩, fun ⟨x,hx,hy⟩ => ⟨⟨x,hx⟩,hy⟩⟩
  rw [hR] at hDim
  change finrank F W ≤ 2 at hA
  apply gale_projection_overlap u A B hPairs
  change finrank F (W.map K.mkQ) ≤ 1
  omega

def galeEvaluation {ι : Type*} (K : Submodule F (ι → F)) (i : ι) : Dual F K :=
  (LinearMap.proj i).comp K.subtype

theorem gale_rows_outside_cut_are_independent_in_pairs
    {ι K : Type*} [DecidableEq ι] [AddCommGroup K] [Module F K] [Module.Finite F K]
    (u : ι → Dual F K) (A : Finset ι) {i j : ι} (hij : i ≠ j)
    (hDim : finrank F (((LinearMap.pi fun a : A => u a.1) :
      K →ₗ[F] (A → F)).ker) = 2)
    (hInj : ∀ x, (∀ a ∈ A, u a x = 0) → u i x = 0 → u j x = 0 → x = 0) :
    let W := labelSpan (F := F) u A
    finrank F (labelSpan (F := F) (fun a => W.mkQ (u a)) {i,j}) = 2 := by
  classical
  let W := labelSpan (F := F) u A
  let P : K →ₗ[F] (A → F) := LinearMap.pi fun a : A => u a.1
  let U := P.ker
  let f := ((u i).prod (u j)).domRestrict U
  have hVanish (x : U) (l : Dual F K) (hl : l ∈ W) : l x.1 = 0 := by
    let ev : Dual F K →ₗ[F] F := Module.Dual.eval F K x.1
    have hLe : W ≤ ev.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact congrFun x.2 ⟨a,ha⟩
    exact hLe hl
  have hfInj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    ext x
    rw [Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun h => h.symm ▸ f.ker.zero_mem⟩
    have he : (u i x.1,u j x.1) = (0,0) := hx
    apply Subtype.ext
    exact hInj x.1 (fun a ha => congrFun x.2 ⟨a,ha⟩)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hd : finrank F U = finrank F (F × F) := by
    rw [Module.finrank_prod,Module.finrank_self]
    exact hDim
  have hfSurj : Function.Surjective f :=
    LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hfInj).trans hd))
  let v (a : ι) := W.mkQ (u a)
  have hv₂ : LinearIndependent F (![v i,v j] : Fin 2 → (Dual F K) ⧸ W) := by
    rw [linearIndependent_fin2]
    change v j ≠ 0 ∧ ∀ c : F, c • v j ≠ v i
    constructor
    · intro h
      have he : u j ∈ W := by
        change W.mkQ (u j) = 0 at h
        rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨x,hx⟩ := hfSurj (0,1)
      have h := hVanish x _ he
      have hxj : u j x.1 = 1 := congrArg Prod.snd hx
      rw [hxj] at h
      exact one_ne_zero h
    · intro c h
      have he : c • u j - u i ∈ W := by
        have hz : W.mkQ (c • u j - u i) = 0 := by
          rw [map_sub,map_smul]
          exact sub_eq_zero.mpr h
        rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨x,hx⟩ := hfSurj (1,0)
      have h := hVanish x _ he
      have hxi : u i x.1 = 1 := congrArg Prod.fst hx
      have hxj : u j x.1 = 0 := congrArg Prod.snd hx
      change c * u j x.1 - u i x.1 = 0 at h
      simp [hxi,hxj] at h
  have hSet : Set.range (![v i,v j] : Fin 2 → (Dual F K) ⧸ W) =
      v '' (({i,j} : Finset ι) : Set ι) := by
    ext u
    constructor
    · rintro ⟨k,rfl⟩
      fin_cases k
      · exact ⟨i,Finset.mem_insert_self _ _,rfl⟩
      · exact ⟨j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),rfl⟩
    · rintro ⟨k,hk,rfl⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨0,rfl⟩
      · rw [Finset.mem_singleton.mp hk]
        exact ⟨1,rfl⟩
  have h := finrank_span_eq_card hv₂
  rw [hSet,Fintype.card_fin] at h
  exact h

omit [DecidableEq ι] in
theorem labelSpan_positive_of_nonzero
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (A : Finset ι) (hA : A.Nonempty) :
    1 ≤ finrank F (labelSpan (F := F) v A) := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hA
  have hmem : v i ∈ labelSpan (F := F) v A := Submodule.subset_span ⟨i,hi,rfl⟩
  have hEq : labelSpan (F := F) v A = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [hEq,Submodule.mem_bot] at hmem
  exact hv i hmem

theorem quartic_root_adjacency_from_gale_rows {R V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (I : R → Finset ι) (f : ι → V₁) (g : ι → V₂)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hRank : ∀ x, finrank F (labelSpan (F := F) f (I x)) +
      finrank F (labelSpan (F := F) g (I x)) = (I x).card)
    (hQuarticRank : ∀ x, (I x).card = 4 →
      finrank F (labelSpan (F := F) f (I x)) = 2 ∧
        finrank F (labelSpan (F := F) g (I x)) = 2)
    (hFPair : ∀ x, (I x).card = 4 → ∀ i j, i ∉ I x → j ∉ I x → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F) (fun a => (labelSpan (F := F) f (I x)).mkQ (f a)) {i,j}))
    (hGPair : ∀ x, (I x).card = 4 → ∀ i j, i ∉ I x → j ∉ I x → i ≠ j →
      2 ≤ finrank F (labelSpan (F := F) (fun a => (labelSpan (F := F) g (I x)).mkQ (g a)) {i,j}))
    (hDistinct : ∀ x y, x ≠ y → (I x).card = 4 → (I y).card = 4 → I x ≠ I y) :
    (∀ x y, (I x).card = 2 → (I y).card = 4 → 1 ≤ (I x ∩ I y).card) ∧
    (∀ x y, (I x).card = 3 → (I y).card = 4 → 2 ≤ (I x ∩ I y).card) ∧
    (∀ x y, x ≠ y → (I x).card = 4 → (I y).card = 4 →
      (I x ∩ I y).card = 0 ∨ (I x ∩ I y).card = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    have hn : (I x).Nonempty := Finset.card_pos.mp (by omega)
    have hF := labelSpan_positive_of_nonzero (F := F) f hf (I x) hn
    have hG := labelSpan_positive_of_nonzero (F := F) g hg (I x) hn
    have h := hRank x
    have h1 : finrank F (labelSpan (F := F) f (I x)) ≤ 1 := by omega
    have h := gale_rank_one_overlap f (I x) (I y) (hFPair y hy) h1
    omega
  · intro x y hx hy
    have h := hRank x
    by_cases hF : finrank F (labelSpan (F := F) f (I x)) ≤ 1
    · have h := gale_rank_one_overlap f (I x) (I y) (hFPair y hy) hF
      omega
    · have hG : finrank F (labelSpan (F := F) g (I x)) ≤ 1 := by omega
      have h := gale_rank_one_overlap g (I x) (I y) (hGPair y hy) hG
      omega
  · intro x y hxy hx hy
    by_cases he : (I x ∩ I y).card = 0
    · exact Or.inl he
    have hNonempty : (I x ∩ I y).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨i,hi⟩ := hNonempty
    have h3 := gale_rank_two_shared_row_overlap f (I x) (I y) (hFPair y hy)
      (hQuarticRank x hx).1.le i hi (hf i)
    have h4 := Finset.card_le_card (Finset.inter_subset_left : I x ∩ I y ⊆ I x)
    have hn : (I x ∩ I y).card ≠ 4 := by
      intro he
      have hX := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : I x ∩ I y ⊆ I x)
        (by omega)
      have hY := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : I x ∩ I y ⊆ I y)
        (by omega)
      exact hDistinct x y hxy hx hy (hX.symm.trans hY)
    exact Or.inr (by omega)

end OctonionRank
