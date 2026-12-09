import OctonionRank.BorderRank.HeadTest

/-! Each flag certificate bounds the possible next vector separately in
the forty weight blocks. Blocks omitted from the branch list give no new
direction outside the threshold space. -/
namespace OctonionRank.BorderApolarity
open BorderPartition Module Submodule

structure Branch where
  block : Fin 40
  plane : PairPartition
  deriving Repr, DecidableEq

def branchTarget (T : PairPartition) (entries : List Branch) (k : Fin 40) :=
  ((entries.find? fun b => b.block == k).map Branch.plane).getD T

def selectedRows (packed : ℕ) (k : Fin 40) : List ℕ :=
  (List.finRange 4).filterMap fun t =>
    let v := unpack 9 packed (4*k.val+t.val)
    if v = 0 then none else some (v-1)

def flagCheck (a : Mode) (T : PairPartition) (entries : List Branch) (packed : ℕ) :=
  (List.finRange 40).all fun k =>
    headCheck a (blocks a k) T (branchTarget T entries k) (selectedRows packed k)

theorem via_flag {K : Type*} [Field K] [CharP K 2] {a : Mode} {E : PairSpace K}
    (hi : Invariant a E) (T : PairPartition) (hout : ¬ E ≤ pairPlane K T)
    (entries : List Branch) (packed : ℕ) (hc : flagCheck a T entries packed = true) {C : Prop}
    (next : ∀ b ∈ entries, ∀ z : Fin 4 → K, param (blocks a b.block) z ∈ E →
      param (blocks a b.block) z ∉ pairPlane K T → param (blocks a b.block) z ∈ pairPlane K b.plane → C) :
    C := by
  obtain ⟨k,z,hx,hn,hr⟩ := head_parameter hi T hout
  have hq := headCheck_sound a (blocks a k) T _ _
    (List.all_eq_true.mp hc k (List.mem_finRange _)) z hr
  change param (blocks a k) z ∈ pairPlane K (branchTarget T entries k) at hq
  cases hf : entries.find? (fun b => b.block == k) with
  | none => exact (hn (by simpa only [branchTarget, hf, Option.map_none, Option.getD_none] using hq)).elim
  | some b =>
    have hb : b ∈ entries := List.mem_of_find?_eq_some hf
    have hk : b.block = k := beq_iff_eq.mp (show (b.block == k) = true from List.find?_some (p := fun v : Branch => v.block == k) hf)
    subst k
    exact next b hb z hx hn (by simpa only [branchTarget, hf, Option.map_some, Option.getD_some] using hq)

/-- One vector outside a codimension-one subspace spans the missing direction. -/
theorem fill {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {L U E : Submodule K V} (hLU : L ≤ U) (hLE : L ≤ E) (hd : finrank K U ≤ finrank K L + 1)
    {x : V} (hx : x ∈ U) (hy : x ∈ E) (hn : x ∉ L) : U ≤ E := by
  have hlt : L < U ⊓ E := lt_of_le_of_ne (le_inf hLU hLE)
    (fun he => hn (he ▸ (show x ∈ U ⊓ E from ⟨hx, hy⟩)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have he := Submodule.eq_of_le_of_finrank_le (show U ⊓ E ≤ U from inf_le_left) (by omega)
  exact he ▸ inf_le_right

end OctonionRank.BorderApolarity
