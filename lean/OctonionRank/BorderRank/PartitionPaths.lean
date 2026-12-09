import OctonionRank.BorderRank.CoordinatePartitions

/-! A forest of coordinate equalities certifies a containing partition.
The height decreases along every edge towards the indicated representative. -/
namespace OctonionRank.BorderPartition
variable {I K : Type*} [Field K] {n : ℕ}

structure Paths (n : ℕ) where
  result : Partition n
  parent : Partition n
  heights : ℕ
  deriving Repr

def Paths.height (C : Paths n) (i : ℕ) := unpack (n.log2+1) C.heights i

def Paths.check (C : Paths n) (edge : ℕ → ℕ → Bool) := (List.finRange n).all fun i =>
  let p := C.parent.rep i
  C.result.rep i == i.val || (edge i p && C.result.rep p == C.result.rep i &&
    (p == n || C.height p < C.height i))

theorem paths_sound (e : I ≃ Fin n) (C : Paths n) (edge : ℕ → ℕ → Bool)
    (hc : C.check edge = true) (x : I → K)
    (hx : ∀ i : Fin n, ∀ j, edge i j = true → atIndex e x i = atIndex e x j) :
    x ∈ space e K C.result := by
  have hall (i : Fin n) : atIndex e x i = atIndex e x (C.result.rep i) := by
    generalize hd : C.height i = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      have hcheck := List.all_eq_true.mp hc i (List.mem_finRange _)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
      rcases hcheck with he | ⟨⟨he, hr⟩, hp | hh⟩
      · rw [he]
      · rw [hx i _ he, ← hr, hp]
        simp [Partition.rep]
      · have hj : C.parent.rep i ≤ n := by unfold Partition.rep; split <;> simp
        rcases lt_or_eq_of_le hj with hj | hj
        · rw [hx i _ he, ← hr]
          exact ih _ (hh.trans_eq hd) ⟨_,hj⟩ rfl
        · rw [hx i _ he, ← hr, hj]; simp [Partition.rep]
  intro p
  exact (atIndex_coord e x p).symm.trans (hall (e p))

end OctonionRank.BorderPartition
