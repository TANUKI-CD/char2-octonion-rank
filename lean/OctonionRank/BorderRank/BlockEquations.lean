import OctonionRank.BorderRank.WeightBlocks
import OctonionRank.BorderRank.BinaryElimination
import OctonionRank.BorderRank.WeightFlag

/-! Four indeterminates suffice for every pair weight. A four-bit row
represents a linear form in these indeterminates over the ground field. -/
namespace OctonionRank.BorderApolarity
open BorderWeights BorderPartition BinaryElimination
set_option maxRecDepth 6000
variable {K : Type*} [Field K]

def nibble (f : Fin 4 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
    (if f 2 then 4 else 0) + (if f 3 then 8 else 0)

private theorem nibble_bit : ∀ (f : Fin 4 → Bool) (i : Fin 4), (nibble f).testBit i = f i := by decide

theorem eval_nibble (f : Fin 4 → Bool) (z : Fin 4 → K) :
    evalRow (nibble f) z = ∑ t, if f t then z t else 0 := by simp [evalRow, nibble_bit]

def inputForm (b p : ℕ) := nibble fun t => p < 64 && slot b t == p

private def atom (j : ℕ) (p : PairCoord) : K := if (pairIndex p).val = j then 1 else 0

private theorem input_synthesis (b : ℕ) (z : Fin 4 → K) :
    (fun p : PairCoord => evalRow (inputForm b (pairIndex p)) z) =
      ∑ t, z t • atom (slot b t) := by
  funext p
  simp only [inputForm, eval_nibble, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atom]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : slot b t = (pairIndex p).val <;>
    simp_all [(pairIndex p).isLt, eq_comm (a := (pairIndex p).val) (b := slot b t)]

theorem pure_parameterization (a : Mode) (p : PairCoord) {x : PairCoord → K}
    (hx : Pure (pairWeight weight a) (pairWeight weight a p) x) :
    ∃ z : Fin 4 → K, x = fun q => evalRow (inputForm (blocks a (blockNumber a p)) (pairIndex q)) z := by
  let b := blocks a (blockNumber a p)
  refine ⟨fun t => atIndex pairIndex x (slot b t), ?_⟩
  funext q
  have cnt := block_count a p q
  let S := Finset.univ.filter fun t : Fin 4 => slot b t = (pairIndex q).val
  have hc : S.card = if pairWeight weight a q = pairWeight weight a p then 1 else 0 := by
    trans (List.finRange 4).countP (fun t => slot b t == (pairIndex q).val)
    · simpa [S, beq_eq_decide] using (List.nodup_finRange 4).card_eq_countP
        (P := fun t => slot b t = (pairIndex q).val)
    · exact cnt
  change x q = evalRow (inputForm b (pairIndex q)) _
  rw [inputForm, eval_nibble]
  have he : (∑ t : Fin 4, if (decide ((pairIndex q).val < 64) && (slot b t == (pairIndex q).val))
        then atIndex pairIndex x (slot b t) else 0) = ∑ _t ∈ S, x q := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : slot b t = (pairIndex q).val <;> simp [h, (pairIndex q).isLt]
  rw [he, Finset.sum_const, hc]
  split
  · simp
  · next hn => simp [hx q hn]

private def arrow (r : Root) (a : Mode) (p q : ℕ) : Bool :=
  let v := pairIndex.symm (Fin.ofNat 64 p)
  let u := pairIndex.symm (Fin.ofNat 64 q)
  p < 64 && q < 64 && p != q &&
    (v.1 == u.1 || weight a u.1 + step r == weight a v.1) &&
    (v.2 == u.2 || weight (nextMode a) u.2 + step r == weight (nextMode a) v.2)

def raisedForm (b : ℕ) (a : Mode) (r : Root) (p : ℕ) :=
  nibble fun t => arrow r a p (slot b t)

private theorem action_atom (a : Mode) (r : Root) (j : ℕ) (p : PairCoord) :
    pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a)) (atom j) p - atom j p =
      if arrow r a (pairIndex p) j then 1 else 0 := by
  rw [pairAction_apply]
  by_cases hj : j < 64
  · let q := pairIndex.symm ⟨j,hj⟩
    have hq : (pairIndex q).val = j := congrArg Fin.val (pairIndex.apply_symm_apply _)
    have hq' (v : PairCoord) : (pairIndex v).val = j ↔ v = q := by
      rw [← hq]; exact Fin.val_inj.trans pairIndex.injective.eq_iff
    simp only [atom, hq', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    change _ - (if p = q then 1 else 0) = _
    have unpack_pair (v : PairCoord) : pairIndex.symm (Fin.ofNat 64 (pairIndex v).val) = v := by
      rw [show Fin.ofNat 64 (pairIndex v).val = pairIndex v by
        apply Fin.ext; exact Nat.mod_eq_of_lt (pairIndex v).isLt, pairIndex.symm_apply_apply]
    rw [← hq]
    simp only [arrow, decide_eq_true (pairIndex p).isLt, decide_eq_true (pairIndex q).isLt,
      Bool.true_and, bne_iff_ne, ne_eq, Fin.val_inj, pairIndex.injective.eq_iff, unpack_pair,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, rootMatrix]
    split_ifs <;> simp_all
  · have hz : atom (K := K) j = 0 := by
      funext q
      simp [atom, show (pairIndex q).val ≠ j from fun h => hj (h ▸ (pairIndex q).isLt)]
    simp [hz, arrow, hj]

theorem raised_synthesis (a : Mode) (r : Root) (b : ℕ) (z : Fin 4 → K) (p : PairCoord) :
    let x (q : PairCoord) := evalRow (inputForm b (pairIndex q)) z
    pairAction (rootMatrix K r a) (rootMatrix K r (nextMode a)) x p - x p =
      evalRow (raisedForm b a r (pairIndex p)) z := by
  dsimp only
  have hp := congrFun (input_synthesis b z) p
  rw [input_synthesis, hp, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib,
    raisedForm, eval_nibble]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, action_atom]
  split <;> simp

@[simp] theorem inputForm_end (b : ℕ) : inputForm b 64 = 0 := by simp [inputForm, nibble]
@[simp] theorem raisedForm_end (b : ℕ) (a : Mode) (r : Root) : raisedForm b a r 64 = 0 := by
  simp [raisedForm, nibble, arrow]

end OctonionRank.BorderApolarity
