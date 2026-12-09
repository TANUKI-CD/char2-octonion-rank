import OctonionRank.BorderRank.HeadTest

/-! A vector supported in one pair-weight block has at most four nonzero
coordinate values. Relabeling its distinct values by 1 through 4 preserves
exactly the coordinate equalities and zeros that define the partitions. -/
namespace OctonionRank.BorderApolarity
open BorderPartition BinaryElimination
variable {K : Type*} [Field K]

def selected {A : Type*} [Zero A] (b p : ℕ) (v : Fin 4 → A) : A :=
  if p < 64 then
    if slot b 0 = p then v 0 else if slot b 1 = p then v 1 else
    if slot b 2 = p then v 2 else if slot b 3 = p then v 3 else 0
  else 0

private theorem slots_unique : ∀ (a : Mode) (k : Fin 40) (t s : Fin 4),
    slot (blocks a k) t < 64 → slot (blocks a k) t = slot (blocks a k) s → t = s := by decide

private theorem param_at (a : Mode) (k : Fin 40) (z : Fin 4 → K) (p : ℕ) :
    atIndex pairIndex (param (blocks a k) z) p = selected (blocks a k) p z := by
  by_cases hp : p < 64
  · let b := blocks a k
    simp only [atIndex, dite_eq_left hp, param, Equiv.apply_symm_apply, inputForm, eval_nibble,
      hp, decide_true, Bool.true_and, beq_iff_eq]
    have hu (t s : Fin 4) (hts : t ≠ s) (ht : slot b t = p) : slot b s ≠ p := fun hs =>
      hts (slots_unique a k t s (ht ▸ hp) (ht.trans hs.symm))
    change (∑ t : Fin 4, if slot b t = p then z t else 0) = selected b p z
    rw [Fin.sum_univ_four]
    simp only [selected, ite_eq_left hp]
    have h01 := hu 0 1 (by decide)
    have h02 := hu 0 2 (by decide)
    have h03 := hu 0 3 (by decide)
    have h12 := hu 1 2 (by decide)
    have h13 := hu 1 3 (by decide)
    have h23 := hu 2 3 (by decide)
    split_ifs <;> simp_all
  · simp [atIndex, selected, hp]

def digit (c : Fin 625) (t : Fin 4) : Fin 5 := ⟨(c.val / 5^t.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem digits_cover (f : Fin 4 → Fin 5) : ∃ c, digit c = f := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  let n := (f 0).val + 5*(f 1).val + 25*(f 2).val + 125*(f 3).val
  have hn : n < 625 := by dsimp [n]; omega
  refine ⟨⟨n,hn⟩, ?_⟩
  funext t
  apply Fin.ext
  fin_cases t <;> simp [digit, n] <;> omega

def patternMem (b : ℕ) (c : Fin 625) (P : PairPartition) :=
  (List.finRange 64).all fun i => selected b i (digit c) == selected b (P.rep i) (digit c)

theorem exists_pattern (a : Mode) (k : Fin 40) (z : Fin 4 → K) :
    ∃ c : Fin 625, ∀ P : PairPartition,
      param (blocks a k) z ∈ pairPlane K P ↔ patternMem (blocks a k) c P = true := by
  classical
  let color (v : K) : Fin 5 := if v = 0 then 0 else (Function.invFun z v).succ
  let decode : Fin 5 → K := Fin.cases 0 z
  have hzero : color 0 = 0 := by simp [color]
  have hd (i : Fin 4) : decode (color (z i)) = z i := by
    by_cases h : z i = 0
    · simp [color, decode, h]
    · simp [color, decode, h, Function.apply_invFun_apply]
  obtain ⟨c, hc⟩ := digits_cover (color ∘ z)
  let b := blocks a k
  have hcol (j : ℕ) : selected b j (digit c) = color (selected b j z) := by
    rw [hc]; unfold selected; split_ifs <;> simp [hzero]
  have hdec (j : ℕ) : decode (selected b j (digit c)) = selected b j z := by
    rw [hc]; unfold selected; split_ifs <;> first | exact hd _ | rfl
  refine ⟨c, fun P => ?_⟩
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    apply beq_iff_eq.mpr
    rw [hcol, hcol]
    exact congrArg color (by simpa only [param_at] using atIndex_rep pairIndex h i)
  · intro h p
    have he := beq_iff_eq.mp (List.all_eq_true.mp h (pairIndex p) (List.mem_finRange _))
    have hh : selected b (pairIndex p) z = selected b (P.rep (pairIndex p)) z :=
      (hdec _).symm.trans ((congrArg decode he).trans (hdec _))
    exact (atIndex_coord pairIndex _ p).symm.trans ((param_at a k z _).trans
      (hh.trans (param_at a k z _).symm))

end OctonionRank.BorderApolarity
