import OctonionRank.BorderRank.HeadTest
import OctonionRank.BorderRank.PartitionPaths
import OctonionRank.BorderRank.ProlongationBound

/-! For coordinate partitions the equations on triple tensors are
coordinate equalities. Forests certify all dimension bounds used in the
two prolongations and the common triple intersection. -/
namespace OctonionRank.BorderApolarity
open BorderPartition Module Submodule

def sliceIndex (a : Mode) (h : Site) (p : ℕ) :=
  if hp : p < 64 then (tripleIndex (cycleCoord a (pairIndex.symm ⟨p,hp⟩) h)).val else 512

private theorem at_slice {K : Type*} [Field K] (x : TripleCoord → K) (a : Mode) (h : Site) (p : ℕ) :
    atIndex pairIndex (fun v => x (cycleCoord a v h)) p =
      atIndex tripleIndex x (sliceIndex a h p) := by
  by_cases hp : p < 64 <;> simp [sliceIndex, atIndex, hp, (tripleIndex _).isLt]

def sliceRep (a : Mode) (P : PairPartition) (j : ℕ) :=
  if hj : j < 512 then
    let v := (cycleEquiv a).symm (tripleIndex.symm ⟨j,hj⟩)
    sliceIndex a v.1 (P.rep (pairIndex v.2))
  else 512

private theorem sliceRep_eq {K : Type*} [Field K] (x : TripleCoord → K) (a : Mode) (P : PairPartition)
    (hx : ∀ h, (fun p => x (cycleCoord a p h)) ∈ pairPlane K P) (j : ℕ) :
    atIndex tripleIndex x j = atIndex tripleIndex x (sliceRep a P j) := by
  by_cases hj : j < 512
  · let t := tripleIndex.symm ⟨j,hj⟩
    let v := (cycleEquiv a).symm t
    have he : cycleCoord a v.2 v.1 = t := (cycleEquiv a).apply_symm_apply t
    have h := hx v.1 v.2
    change x (cycleCoord a v.2 v.1) =
      atIndex pairIndex (fun p => x (cycleCoord a p v.1)) _ at h
    rw [he, at_slice] at h
    simpa only [sliceRep, atIndex, dite_eq_left hj, t, v] using h
  · simp [sliceRep, atIndex, hj]

def exchangeIndex (s : Bool) (j : ℕ) :=
  if hj : j < 512 then (tripleIndex (exchange s (tripleIndex.symm ⟨j,hj⟩))).val else 512

def prolongEdge (P : PairPartition) (s : Bool) (i j : ℕ) :=
  sliceRep 0 P i == sliceRep 0 P j || exchangeIndex s i == j

theorem prolongation_paths {K : Type*} [Field K] (P : PairPartition) (s : Bool) (C : Paths 512)
    (hc : C.check (prolongEdge P s) = true) :
    prolongation (pairPlane K P) s ≤ space tripleIndex K C.result := by
  intro x hx
  apply paths_sound tripleIndex C _ hc
  intro i j he
  simp only [prolongEdge, Bool.or_eq_true] at he
  rcases he with he | he
  · have eq := sliceRep_eq x 0 P (fun h => hx.1 h)
    exact (eq i).trans ((congrArg (atIndex tripleIndex x) (beq_iff_eq.mp he)).trans (eq j).symm)
  · rw [← beq_iff_eq.mp he]
    simpa [exchangeIndex, i.isLt, atIndex] using (hx.2 (tripleIndex.symm i)).symm

def commonEdge (P : Mode → PairPartition) (i j : ℕ) :=
  (List.finRange 3).any fun a => sliceRep a (P a) i == sliceRep a (P a) j

theorem intersection_paths {K : Type*} [Field K] (P : Mode → PairPartition) (C : Paths 512)
    (hc : C.check (commonEdge P) = true) :
    tripleIntersection (fun a => pairPlane K (P a)) ≤ space tripleIndex K C.result := by
  intro x hx
  apply paths_sound tripleIndex C _ hc
  intro i j he
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp he
  have eq := sliceRep_eq x a (P a) (hx a)
  exact (eq i).trans ((congrArg (atIndex tripleIndex x) (beq_iff_eq.mp ha)).trans (eq j).symm)

def sliceCheck (C : Partition 512) (h : Site) (G : PairPartition) := (List.finRange 64).all
  fun i => C.rep (sliceIndex 0 h i) == C.rep (sliceIndex 0 h (G.rep i))

theorem sliceCheck_sound {K : Type*} [Field K] (C : Partition 512) (h : Site) (G : PairPartition)
    (hc : sliceCheck C h G = true) {x : TripleCoord → K} (hx : x ∈ space tripleIndex K C) :
    pairSlice h x ∈ pairPlane K G := by
  intro p
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc (pairIndex p) (List.mem_finRange _))
  have hs := (atIndex_rep tripleIndex hx _).trans ((congrArg (atIndex tripleIndex x) he).trans
    (atIndex_rep tripleIndex hx _).symm)
  rw [← at_slice, ← at_slice, atIndex_coord] at hs
  exact hs

end OctonionRank.BorderApolarity
