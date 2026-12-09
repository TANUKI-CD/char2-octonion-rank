import OctonionRank.LowerBound.SingularSixCircuitGalePoleProof
import OctonionRank.LowerBound.SingularThreeTwelveGaleSetup
import OctonionRank.LowerBound.SingularSixCircuitPencilCoordinates

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F] {r : ℕ}

section Translate

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)

/-- The underlying label set of a set of local labels. -/
noncomputable def localLabels (J : Finset (canonicalLocal d)) : Finset (Fin r) := J.map (Function.Embedding.subtype _)

theorem mem_localLabels (J : Finset (canonicalLocal d)) (t : Fin r) :
    t ∈ localLabels d J ↔ ∃ h : t ∈ canonicalLocal d, (⟨t,h⟩ : canonicalLocal d) ∈ J := by
  simp [localLabels]

/-- The second-side defect of local labels is the dimension of the second inputs killed by the
other local labels, modulo those killed by all local labels. -/
theorem galeLossB_localSecond (J : Finset (canonicalLocal d)) :
    galeLossB (localSecond d) J + finrank F (labelKernel d.b (canonicalLocal d)) =
      finrank F (labelKernel d.b (canonicalLocal d \ localLabels d J)) := by
  let K1 := labelKernel d.b (canonicalLocal d \ localLabels d J)
  let f := (localSecond d).domRestrict K1
  have hRange : LinearMap.range f = (LinearMap.range (localSecond d) ⊓ labelSupported J : Submodule F _) := by
    ext w
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨⟨y.1,rfl⟩,fun i hi => ?_⟩
      change dot (d.b i.1) y.1 = 0
      apply (mem_labelKernel _ _ _).mp y.2
      simp only [Finset.mem_sdiff,i.2,true_and,mem_localLabels]
      rintro ⟨_,h⟩; exact hi h
    · rintro ⟨⟨y,rfl⟩,hs⟩
      refine ⟨⟨y,(mem_labelKernel _ _ _).mpr (fun t ht => ?_)⟩,rfl⟩
      obtain ⟨ht1,ht2⟩ := Finset.mem_sdiff.mp ht
      have := hs ⟨t,ht1⟩ (fun h => ht2 ((mem_localLabels d J t).mpr ⟨ht1,h⟩))
      exact this
  have hKer : finrank F (LinearMap.ker f) = finrank F (labelKernel d.b (canonicalLocal d)) := by
    have hle : labelKernel d.b (canonicalLocal d) ≤ K1 := by
      intro y hy
      exact (mem_labelKernel _ _ _).mpr (fun t ht => (mem_labelKernel _ _ _).mp hy t (Finset.mem_sdiff.mp ht).1)
    let e : LinearMap.ker f ≃ₗ[F] labelKernel d.b (canonicalLocal d) :=
      { toFun := fun y => ⟨y.1.1,by
          rw [← localSecond_ker]; exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2)⟩
        invFun := fun y => ⟨⟨y.1,hle y.2⟩,by
          apply LinearMap.mem_ker.mpr
          change localSecond d y.1 = 0
          have h : y.1 ∈ LinearMap.ker (localSecond d) := by rw [localSecond_ker]; exact y.2
          exact h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [hRange,hKer] at h
  exact h

theorem localOutput_single (i : canonicalLocal d) : localOutput d (Pi.single i 1) = d.c i.1 := by
  rw [localOutput_apply]
  simp [Pi.single_apply]

/-- The output-side defect of local labels. -/
theorem galeLossC_localOutput (J : Finset (canonicalLocal d)) :
    galeLossC (localOutput d) J + finrank F (labelKernel d.c (canonicalLocal d)) =
      finrank F (labelKernel d.c (canonicalLocal d \ localLabels d J)) := by
  let K1 := labelKernel d.c (canonicalLocal d \ localLabels d J)
  let f := (outputEvaluation (localOutput d)).domRestrict K1
  have hOE (z : Vec 8 F) (i : canonicalLocal d) : outputEvaluation (localOutput d) z i = dot (d.c i.1) z := by
    change dot (localOutput d (Pi.single i 1)) z = _
    rw [localOutput_single]
  have hRange : LinearMap.range f =
      (LinearMap.range (outputEvaluation (localOutput d)) ⊓ labelSupported J : Submodule F _) := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨⟨z.1,rfl⟩,fun i hi => ?_⟩
      change outputEvaluation (localOutput d) z.1 i = 0
      rw [hOE]
      apply (mem_labelKernel _ _ _).mp z.2
      simp only [Finset.mem_sdiff,i.2,true_and,mem_localLabels]
      rintro ⟨_,h⟩; exact hi h
    · rintro ⟨⟨z,rfl⟩,hs⟩
      refine ⟨⟨z,(mem_labelKernel _ _ _).mpr (fun t ht => ?_)⟩,rfl⟩
      obtain ⟨ht1,ht2⟩ := Finset.mem_sdiff.mp ht
      have := hs ⟨t,ht1⟩ (fun h => ht2 ((mem_localLabels d J t).mpr ⟨ht1,h⟩))
      rw [hOE] at this
      exact this
  have hKer : finrank F (LinearMap.ker f) = finrank F (labelKernel d.c (canonicalLocal d)) := by
    have hle : labelKernel d.c (canonicalLocal d) ≤ K1 := by
      intro y hy
      exact (mem_labelKernel _ _ _).mpr (fun t ht => (mem_labelKernel _ _ _).mp hy t (Finset.mem_sdiff.mp ht).1)
    have hk (z : Vec 8 F) : outputEvaluation (localOutput d) z = 0 ↔ z ∈ labelKernel d.c (canonicalLocal d) := by
      rw [mem_labelKernel]
      constructor
      · intro h t ht
        have := congrFun h ⟨t,ht⟩
        rwa [hOE] at this
      · intro h; funext i; rw [hOE]; exact h i.1 i.2
    let e : LinearMap.ker f ≃ₗ[F] labelKernel d.c (canonicalLocal d) :=
      { toFun := fun z => ⟨z.1.1,(hk z.1.1).mp (LinearMap.mem_ker.mp z.2)⟩
        invFun := fun z => ⟨⟨z.1,hle z.2⟩,LinearMap.mem_ker.mpr ((hk z.1).mpr z.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [hRange,hKer] at h
  exact h

end Translate

end OctonionRank
