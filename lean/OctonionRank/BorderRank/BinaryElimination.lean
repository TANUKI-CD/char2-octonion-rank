import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Bitwise

/-! Elimination of binary linear equations over any field of characteristic
two. A natural number encodes the support of one row. Each successful
reduction is a linear combination of the supplied equations. -/
namespace OctonionRank.BinaryElimination
variable {K : Type*} [Field K] [CharP K 2] {n : ℕ}

def evalRow (r : ℕ) (x : Fin n → K) : K := ∑ i : Fin n, if r.testBit i then x i else 0

omit [CharP K 2] in
@[simp] theorem evalRow_zero (x : Fin n → K) : evalRow 0 x = 0 := by simp [evalRow]

theorem evalRow_xor (r s : ℕ) (x : Fin n → K) :
    evalRow (r ^^^ s) x = evalRow r x + evalRow s x := by
  rw [evalRow, evalRow, evalRow, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : r.testBit i <;> cases h' : s.testBit i <;>
    simp [Nat.testBit_xor, h, h', CharTwo.add_self_eq_zero]

abbrev Pivots := List (ℕ × ℕ)

def reduce : Pivots → ℕ → ℕ
  | [], r => r
  | (p, v) :: b, r => reduce b (if r.testBit p then r ^^^ v else r)

def insert (b : Pivots) (r : ℕ) : Pivots :=
  let s := reduce b r
  if s = 0 then b else b ++ [(s.log2, s)]

def echelon (rows : List ℕ) : Pivots := rows.foldl insert []

def Vanishes (x : Fin n → K) (rows : List ℕ) : Prop := ∀ r ∈ rows, evalRow r x = 0

private def PivotZeros (x : Fin n → K) (b : Pivots) : Prop := ∀ t ∈ b, evalRow t.2 x = 0

private theorem eval_reduce (x : Fin n → K) (b : Pivots) (h : PivotZeros x b) (r : ℕ) :
    evalRow (reduce b r) x = evalRow r x := by
  induction b generalizing r with
  | nil => rfl
  | cons t b ih =>
    obtain ⟨p,v⟩ := t
    rw [reduce, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    split
    · rw [evalRow_xor, h (p,v) List.mem_cons_self, add_zero]
    · rfl

private theorem insert_zeros (x : Fin n → K) (b : Pivots) (hb : PivotZeros x b)
    (r : ℕ) (hr : evalRow r x = 0) : PivotZeros x (insert b r) := by
  dsimp [insert]
  split
  · exact hb
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hb t h
    · obtain rfl := List.mem_singleton.mp h
      exact (eval_reduce x b hb r).trans hr

private theorem fold_zeros (x : Fin n → K) (rows : List ℕ) (hr : Vanishes x rows)
    (b : Pivots) (hb : PivotZeros x b) : PivotZeros x (rows.foldl insert b) := by
  induction rows generalizing b with
  | nil => exact hb
  | cons r rows ih =>
    exact ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) _
      (insert_zeros x b hb r (hr _ List.mem_cons_self))

/-- Test that all target equations follow from a list of binary rows. -/
def impliesRows (rows targets : List ℕ) : Bool :=
  let b := echelon rows
  targets.all fun r => reduce b r == 0

theorem vanishes_of_implies {rows targets : List ℕ} (h : impliesRows rows targets = true)
    (x : Fin n → K) (hx : Vanishes x rows) : Vanishes x targets := by
  intro r hr
  have hb : PivotZeros x (echelon rows) := fold_zeros x rows hx [] (by simp [PivotZeros])
  have he := eval_reduce x _ hb r
  have hz : reduce (echelon rows) r = 0 := beq_iff_eq.mp (List.all_eq_true.mp h r hr)
  simpa only [hz, evalRow_zero] using he.symm

end OctonionRank.BinaryElimination
