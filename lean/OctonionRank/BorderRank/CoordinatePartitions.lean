import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic

/-! Coordinate subspaces described by equations of the form xᵢ = xⱼ or
xᵢ = 0. A table lists one representative per coordinate. The extra index
n represents zero. Tables are packed as natural numbers for kernel replay. -/
namespace OctonionRank.BorderPartition
open Module Submodule

structure Partition (n : ℕ) where
  table : ℕ
  deriving DecidableEq, Repr

def unpack (width table i : ℕ) := (table >>> (width*i)) % 2^width

def Partition.rep {n : ℕ} (P : Partition n) (i : ℕ) : ℕ :=
  if i < n then min n (unpack (n.log2+1) P.table i) else n

variable {n : ℕ} {I K : Type*} [Field K] (e : I ≃ Fin n)

def atIndex (x : I → K) (j : ℕ) := if hj : j < n then x (e.symm ⟨j,hj⟩) else 0

@[simp] theorem atIndex_coord (x : I → K) (i : I) : atIndex e x (e i) = x i := by
  simp [atIndex, (e i).isLt]

@[simp] theorem atIndex_end (x : I → K) : atIndex e x n = 0 := by simp [atIndex]

def space (K : Type*) [Field K] (P : Partition n) : Submodule K (I → K) where
  carrier := {x | ∀ i, x i = atIndex e x (P.rep (e i))}
  zero_mem' := by intro i; simp [atIndex]
  add_mem' := by
    intro x y hx hy i
    change x i + y i = _
    rw [hx i, hy i]
    simp only [atIndex]
    split <;> simp
  smul_mem' := by
    intro c x hx i
    change c * x i = _
    rw [hx i]
    simp only [atIndex]
    split <;> simp

theorem atIndex_rep {P : Partition n} {x : I → K} (hx : x ∈ space e K P) (i : ℕ) :
    atIndex e x i = atIndex e x (P.rep i) := by
  by_cases hi : i < n
  · simpa [atIndex, hi] using hx (e.symm ⟨i,hi⟩)
  · simp [atIndex, Partition.rep, hi]

def refines (P Q : Partition n) : Bool :=
  (List.finRange n).all fun i => P.rep i == P.rep (Q.rep i)

theorem space_le {P Q : Partition n} (h : refines P Q = true) : space e K P ≤ space e K Q := by
  intro x hx i
  have hi := List.all_eq_true.mp h (e i) (List.mem_finRange _)
  exact (hx i).trans ((congrArg (atIndex e x) (beq_iff_eq.mp hi)).trans
    (atIndex_rep e hx _).symm)

def valid (P : Partition n) : Bool :=
  (List.finRange n).all fun i => P.rep (P.rep i) == P.rep i

def free (P : Partition n) : Finset (Fin n) := Finset.univ.filter fun i => P.rep i = i

def dimension (P : Partition n) := (free P).card

theorem finrank_space [Fintype I] (P : Partition n) (h : valid P = true) :
    finrank K (space e K P) = dimension P := by
  classical
  let f : (space e K P) →ₗ[K] (free P → K) :=
    (LinearMap.pi fun j => LinearMap.proj (e.symm j.val)).comp (space e K P).subtype
  have hid (i : Fin n) : P.rep (P.rep i) = P.rep i :=
    beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange _))
  have hfix (j : free P) : P.rep j.val = j.val := (Finset.mem_filter.mp j.prop).2
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    apply Subtype.ext
    funext i
    rw [x.prop i]
    by_cases hm : P.rep (e i) < n
    · let j : Fin n := ⟨_, hm⟩
      have hj : j ∈ free P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid (e i)⟩
      exact (dite_eq_left hm).trans (congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩)
    · exact dite_eq_right hm
  have hs : Function.Surjective f := by
    intro y
    let v (i : I) := if hj : P.rep (e i) < n then
      y ⟨⟨_, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid (e i)⟩⟩ else 0
    have hv : v ∈ space e K P := by
      intro i
      by_cases hj : P.rep (e i) < n
      · simp [atIndex, v, hj, hid]
      · simp [atIndex, v, hj]
    refine ⟨⟨v,hv⟩, ?_⟩
    funext j
    change v (e.symm j.val) = y j
    simp [v, hfix, j.val.isLt]
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq.trans (by simp [dimension])

end OctonionRank.BorderPartition
