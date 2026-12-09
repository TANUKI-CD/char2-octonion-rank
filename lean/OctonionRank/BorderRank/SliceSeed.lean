import OctonionRank.BorderRank.HeadTest

namespace OctonionRank.BorderApolarity
open Module Submodule BorderPartition

def sliceBit (a : Mode) (h : Site) (i : ℕ) :=
  if hi : i < 64 then
    tripleWeight weight (cycleCoord a (pairIndex.symm ⟨i,hi⟩) h) == 30000
  else false

private theorem binary_weight : ∀ i j k : Site, (zornTensor : Tensor 8 8 8 (ZMod 2)) i j k =
    if tripleWeight weight (i,j,k) = 30000 then 1 else 0 := by
  set_option maxRecDepth 12000 in decide

private theorem zorn_bit {K : Type*} [Field K] [CharP K 2] (a : Mode) (h : Site) (p : PairCoord) :
    tensorCoordinates (zornTensor : Tensor 8 8 8 K) (cycleCoord a p h) =
    if sliceBit a h (pairIndex p) then 1 else 0 := by
  simp only [sliceBit, dite_eq_left (pairIndex p).isLt, pairIndex.symm_apply_apply, beq_iff_eq]
  obtain ⟨i,j,k⟩ := cycleCoord a p h
  rw [tensorCoordinates, ← map_zornTensor (ZMod.castHom (dvd_refl 2) K), binary_weight]
  split <;> simp

def seedCheck (a : Mode) (P : PairPartition) (anchors : Site → Fin 64) :=
  (List.finRange 8).all fun h =>
    ((List.finRange 64).all fun i => sliceBit a h i == sliceBit a h (P.rep i)) &&
    (List.finRange 8).all (fun k => sliceBit a h (anchors k) == (h == k))

theorem seed_le {K : Type*} [Field K] [CharP K 2] (a : Mode) (P : PairPartition)
    (anchors : Site → Fin 64) (hc : seedCheck a P anchors = true) (hd : finrank K (pairPlane K P) ≤ 8)
    (E : PairSpace K) (hs : ∀ h, (fun p => tensorCoordinates zornTensor (cycleCoord a p h)) ∈ E) :
    pairPlane K P ≤ E := by
  let v (h : Site) (p : PairCoord) := tensorCoordinates (zornTensor : Tensor 8 8 8 K) (cycleCoord a p h)
  have checks (h : Site) := List.all_eq_true.mp hc h (List.mem_finRange _)
  have hl : span K (Set.range v) ≤ pairPlane K P := by
    apply span_le.mpr
    rintro _ ⟨h,rfl⟩ p
    have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks h)).1
      (pairIndex p) (List.mem_finRange _))
    change v h p = atIndex pairIndex (v h) _
    by_cases hp : P.rep (pairIndex p) < 64
    · simp [atIndex, hp, v, zorn_bit, he]
    · have hz : sliceBit a h (P.rep (pairIndex p)) = false := by simp [sliceBit, hp]
      simp [atIndex, hp, v, zorn_bit, he, hz]
  have hi : LinearIndependent K v := by
    let f : (PairCoord → K) →ₗ[K] (Site → K) := LinearMap.pi fun k => LinearMap.proj (pairIndex.symm (anchors k))
    apply LinearIndependent.of_comp f
    have he : (f ∘ v) = (1 : Matrix Site Site K).row := by
      funext h k
      have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks h)).2 k (List.mem_finRange _))
      change v h (pairIndex.symm (anchors k)) = _
      simp [v, zorn_bit, he, Matrix.row, Matrix.one_apply]
    rw [he]
    exact Matrix.linearIndependent_rows_of_det_ne_zero (A := (1 : Matrix Site Site K)) (by simp)
  have hdim := finrank_span_eq_card hi
  have he := Submodule.eq_of_le_of_finrank_le hl (hd.trans hdim.ge)
  rw [← he]
  exact span_le.mpr fun _ ⟨h, eq⟩ => eq ▸ hs h

structure PairConditions {K : Type*} [Field K] [CharP K 2] (a : Mode) (E : PairSpace K) : Prop where
  dim : finrank K E = 15
  invariant : Invariant a E
  prolong : ∀ s, 15 ≤ finrank K (prolongation E s)

end OctonionRank.BorderApolarity
