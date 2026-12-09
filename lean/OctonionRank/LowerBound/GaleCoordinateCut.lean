import OctonionRank.LowerBound.GaleOverlap
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module
open scoped BigOperators

variable {F V ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]

theorem linearMap_as_sum_columns (C : (ι → F) →ₗ[F] V) (x : ι → F) :
    C x = ∑ i, x i • C (Pi.single i 1) := by
  have he : (∑ i, x i • (Pi.single i 1 : ι → F)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    C x = C (∑ i, x i • (Pi.single i 1 : ι → F)) := congrArg C he.symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

theorem range_coordinate_cut_eq_labelSpan (C : (ι → F) →ₗ[F] V) (A : Finset ι) :
    (C.domRestrict (termProjection (F := F) A).ker).range =
      labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A) := by
  let P := termProjection (F := F) A
  let W := labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A)
  change (C.domRestrict P.ker).range = W
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change C x.1 ∈ W
    rw [linearMap_as_sum_columns]
    apply W.sum_mem
    intro i _
    by_cases hi : i ∈ A
    · have h : x.1 i = 0 := congrFun x.2 ⟨i,hi⟩
      rw [h, zero_smul]
      exact W.zero_mem
    · exact W.smul_mem _ (Submodule.subset_span
        ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hPi : (Pi.single i 1 : ι → F) ∈ P.ker := by
      apply LinearMap.mem_ker.mpr
      funext j
      change (Pi.single i 1 : ι → F) j.1 = 0
      have h : j.1 ≠ i := fun he => (Finset.mem_sdiff.mp hi).2 (he ▸ j.2)
      simp [h]
    exact ⟨⟨Pi.single i 1,hPi⟩,rfl⟩

theorem gale_cut_of_six_independent_columns
    (C : (ι → F) →ₗ[F] V) (hLabels : Fintype.card ι = 12)
    (A : Finset ι) (hA : A.card = 4)
    (hRank : finrank F (labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A)) = 6)
    (hSix : ∀ D : Finset ι, D ⊆ Finset.univ \ A → D.card = 6 →
      LinearIndependent F (fun i : D => C (Pi.single i.1 1)))
    (i j : ι) (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    finrank F (((termProjection (F := F) A).domRestrict C.ker).ker) = 2 ∧
      ∀ x ∈ C.ker, (∀ a ∈ A, x a = 0) → x i = 0 → x j = 0 → x = 0 := by
  classical
  let P := termProjection (F := F) A
  let J := termEmbedding (F := F) A
  let g := P.domRestrict C.ker
  have hSurj : Function.Surjective P := by
    intro u
    refine ⟨J u, ?_⟩
    funext a
    change termEmbedding A u a.1 = u a
    rw [termEmbedding_apply,dite_eq_left a.2]
  have hcut := rank_after_coordinate_cut C P hSurj
  rw [range_coordinate_cut_eq_labelSpan C A, hRank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, hA] at hcut
  have hFull := C.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,hLabels] at hFull
  have hg := g.finrank_range_add_finrank_ker
  change 6 + 4 = finrank F C.range + finrank F g.range at hcut
  have hDim : finrank F g.ker = 2 := by omega
  have hep : (Finset.univ \ A : Finset ι).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,hLabels,hA]
  let D := (Finset.univ \ A) \ {i,j}
  have hD : D.card = 6 := by
    change ((Finset.univ \ A) \ {i,j}).card = 6
    have hIncl : ({i,j} : Finset ι) ⊆ Finset.univ \ A := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      · rw [Finset.mem_singleton.mp hk]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
    rw [Finset.card_sdiff_of_subset hIncl,hep, Finset.card_insert_of_notMem (by simp [hij]),
      Finset.card_singleton]
  have hLI := hSix D Finset.sdiff_subset hD
  have hK (x : ι → F) (hx : x ∈ C.ker) (hX : ∀ a ∈ A, x a = 0) (hi0 : x i = 0) (hj0 : x j = 0) :
      x = 0 := by
    have hz (k : ι) (hk : k ∉ D) : x k = 0 := by
      by_cases hka : k ∈ A
      · exact hX k hka
      · have hb : k ∈ ({i,j} : Finset ι) :=
          Classical.byContradiction fun hn => hk (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hka⟩,hn⟩)
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hi0
        · rwa [Finset.mem_singleton.mp hb]
    have hsum : ∑ k : D, x k.1 • C (Pi.single k.1 1) = 0 := by
      rw [Finset.sum_coe_sort D (fun k => x k • C (Pi.single k 1))]
      have he : ∑ k ∈ D, x k • C (Pi.single k 1) = ∑ k, x k • C (Pi.single k 1) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        rw [hz k hk,zero_smul]
      rw [he, ← linearMap_as_sum_columns]
      exact hx
    have h := Fintype.linearIndependent_iff.mp hLI (fun k : D => x k.1) hsum
    funext k
    by_cases hk : k ∈ D
    · exact h ⟨k,hk⟩
    · exact hz k hk
  exact ⟨hDim,hK⟩

theorem gale_projected_pairs_of_six_independent_columns
    (C : (ι → F) →ₗ[F] V) (hLabels : Fintype.card ι = 12)
    (A : Finset ι) (hA : A.card = 4)
    (hRank : finrank F (labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A)) = 6)
    (hSix : ∀ D : Finset ι, D ⊆ Finset.univ \ A → D.card = 6 →
      LinearIndependent F (fun i : D => C (Pi.single i.1 1)))
    (i j : ι) (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    let W := labelSpan (F := F) (galeEvaluation C.ker) A
    2 ≤ finrank F (labelSpan (F := F) (fun i => W.mkQ (galeEvaluation C.ker i)) {i,j}) := by
  obtain ⟨hDim,hK⟩ := gale_cut_of_six_independent_columns C hLabels A hA hRank hSix i j hi hj hij
  exact (gale_rows_outside_cut_are_independent_in_pairs (galeEvaluation C.ker) A hij hDim
    (fun x hX hi0 hj0 => Subtype.ext (hK x.1 x.2 hX hi0 hj0))).ge

omit [Fintype ι] in
theorem gale_projected_pairs_transport
    {K : Type*} [AddCommGroup K] [Module F K] [Module.Finite F K]
    (C : (ι → F) →ₗ[F] V) (A : Finset ι)
    (u : ι → Dual F K) (e : C.ker ≃ₗ[F] K)
    (he : ∀ x k, u k (e x) = x.1 k)
    (i j : ι) (hij : i ≠ j)
    (hDim : finrank F (((termProjection (F := F) A).domRestrict C.ker).ker) = 2)
    (hTest : ∀ x ∈ C.ker, (∀ a ∈ A, x a = 0) → x i = 0 → x j = 0 → x = 0) :
    let W := labelSpan (F := F) u A
    2 ≤ finrank F (labelSpan (F := F) (fun k => W.mkQ (u k)) {i,j}) := by
  let g := (termProjection (F := F) A).domRestrict C.ker
  let f : K →ₗ[F] (A → F) := LinearMap.pi fun a => u a.1
  have hg (x : C.ker) : f (e x) = g x := funext fun a => he x a.1
  have hKer (x : C.ker) : e x ∈ f.ker ↔ x ∈ g.ker := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker,hg]
  have hMap : g.ker.map e.toLinearMap = f.ker := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [Submodule.mem_map]
    refine ⟨?_,fun h => ⟨x,(hKer x).mp h,rfl⟩⟩
    rintro ⟨y,hy,heq⟩
    exact (hKer x).mpr ((e.injective heq) ▸ hy)
  let e' := e.ofSubmodules g.ker f.ker hMap
  have hDim' : finrank F f.ker = 2 := e'.finrank_eq.symm.trans hDim
  have hInj (x : K) (hX : ∀ a ∈ A, u a x = 0) (hi0 : u i x = 0) (hj0 : u j x = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := e.surjective x
    have h0 : y.1 = 0 := hTest y.1 y.2
      (fun a ha => (he y a).symm.trans (hX a ha))
      ((he y i).symm.trans hi0) ((he y j).symm.trans hj0)
    rw [show y = 0 from Subtype.ext h0,map_zero]
  exact (gale_rows_outside_cut_are_independent_in_pairs u A hij hDim' hInj).ge

end OctonionRank
