import OctonionRank.BorderRank.BlockEquations

/-! A head certificate selects binary equations induced by the four root
maps on a single weight block. Row reduction proves that every solution
lies in the specified coordinate partition, over any characteristic-two field. -/
namespace OctonionRank.BorderApolarity
open BorderPartition BinaryElimination BorderWeights Module Submodule
variable {K : Type*} [Field K] [CharP K 2]

abbrev PairPartition := Partition 64
abbrev pairPlane (K : Type*) [Field K] (P : PairPartition) := space pairIndex K P

def param (b : ℕ) (z : Fin 4 → K) (p : PairCoord) := evalRow (inputForm b (pairIndex p)) z

omit [CharP K 2] in
private theorem at_form (f : ℕ → ℕ) (hf : f 64 = 0) (z : Fin 4 → K) {j : ℕ} (hj : j ≤ 64) :
    atIndex pairIndex (fun p => evalRow (f (pairIndex p)) z) j = evalRow (f j) z := by
  rcases lt_or_eq_of_le hj with h | rfl
  · simp [atIndex, h]
  · simp [hf]

def relation (f : ℕ → ℕ) (P : PairPartition) (i : ℕ) := f i ^^^ f (P.rep i)

theorem in_partition_iff (f : ℕ → ℕ) (hf : f 64 = 0) (z : Fin 4 → K) (P : PairPartition) :
    (fun p => evalRow (f (pairIndex p)) z) ∈ pairPlane K P ↔
      ∀ i : Fin 64, evalRow (relation f P i) z = 0 := by
  have hh (i : ℕ) : P.rep i ≤ 64 := by unfold Partition.rep; split <;> simp
  have he (i : ℕ) : evalRow (relation f P i) z = 0 ↔ evalRow (f i) z = evalRow (f (P.rep i)) z := by
    rw [relation, evalRow_xor, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  constructor
  · intro h i
    apply (he i).2
    simpa only [Equiv.apply_symm_apply, at_form f hf z (hh i)] using h (pairIndex.symm i)
  · intro h p
    exact ((he _).1 (h (pairIndex p))).trans (at_form f hf z (hh _)).symm

def headRow (a : Mode) (b : ℕ) (P : PairPartition) (j : ℕ) :=
  relation (raisedForm b a (Fin.ofNat 4 (j/64))) P (j%64)

def headCheck (a : Mode) (b : ℕ) (P Q : PairPartition) (witness : List ℕ) :=
  impliesRows (witness.map (headRow a b P)) ((List.range 64).map (relation (inputForm b) Q))

theorem headCheck_sound (a : Mode) (b : ℕ) (P Q : PairPartition) (witness : List ℕ)
    (hc : headCheck a b P Q witness = true) (z : Fin 4 → K)
    (h : ∀ r, pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a)) (param b z) -
      param b z ∈ pairPlane K P) : param b z ∈ pairPlane K Q := by
  have hz : Vanishes z (witness.map (headRow a b P)) := by
    intro row hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    let r := Fin.ofNat 4 (j/64)
    have he : pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a)) (param b z) -
        param b z = fun p => evalRow (raisedForm b a r (pairIndex p)) z :=
      funext (raised_synthesis a r b z)
    have hm := h r
    rw [he] at hm
    exact (in_partition_iff _ (raisedForm_end ..) z P).1 hm ⟨j%64,Nat.mod_lt _ (by decide)⟩
  apply (in_partition_iff _ (inputForm_end b) z Q).2
  intro i
  exact vanishes_of_implies hc z hz _ (List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩)

def rootAction (K : Type*) [Field K] (a : Mode) (r : Root) :=
  pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a))

structure Invariant (a : Mode) (E : PairSpace K) : Prop where
  graded : Graded (pairWeight weight a) E
  stable : ∀ r, E.map (rootAction K a r) ≤ E

omit [CharP K 2] in
theorem head_parameter {a : Mode} {E : PairSpace K} (hE : Invariant a E)
    (P : PairPartition) (h : ¬ E ≤ pairPlane K P) :
    ∃ (k : Fin 40) (z : Fin 4 → K), param (blocks a k) z ∈ E ∧
      param (blocks a k) z ∉ pairPlane K P ∧ ∀ r,
        rootAction K a r (param (blocks a k) z) - param (blocks a k) z ∈ pairPlane K P := by
  obtain ⟨d, hd, x, hx, hn, hp, hr⟩ := exists_head _
    (fun r => root_triangular (K := K) r a) hE.graded hE.stable h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨z, he⟩ := pure_parameterization a p hp
  change x = param (blocks a (blockNumber a p)) z at he
  subst x
  exact ⟨blockNumber a p, z, hx, hn, hr⟩

end OctonionRank.BorderApolarity
