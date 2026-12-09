import OctonionRank.BorderRank.Incidence
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Simultaneous changes of coordinates in the three factors carry incidence
triples to incidence triples. We need only involutions. -/
namespace OctonionRank.BorderApolarity
open Matrix Submodule Module
open scoped Kronecker
variable {K : Type*} [Field K]

set_option maxRecDepth 8000

abbrev SiteMatrix (K : Type*) := Matrix Site Site K

def pairAction (A B : SiteMatrix K) := (A ⊗ₖ B).mulVecLin
def tripleAction (A B C : SiteMatrix K) := (A ⊗ₖ (B ⊗ₖ C)).mulVecLin

theorem pairAction_apply (A B : SiteMatrix K) (x : PairCoord → K) (p : PairCoord) :
    pairAction A B x p = ∑ q : PairCoord, (A p.1 q.1 * B p.2 q.2) * x q := rfl

theorem tripleAction_apply (A B C : SiteMatrix K) (x : TripleCoord → K) (p : TripleCoord) :
    tripleAction A B C x p =
      ∑ q : TripleCoord, (A p.1 q.1 * (B p.2.1 q.2.1 * C p.2.2 q.2.2)) * x q := rfl

def cycleEquiv (a : Mode) : (Site × PairCoord) ≃ TripleCoord where
  toFun z := cycleCoord a z.2 z.1
  invFun p := ![(p.2.2,p.1,p.2.1), p, (p.2.1,p.2.2,p.1)] a
  left_inv p := by fin_cases a <;> rfl
  right_inv p := by fin_cases a <;> rfl

private theorem slice_formula (M : Mode → SiteMatrix K) (x : TripleCoord → K) (a : Mode)
    (h : Site) : (fun p => tripleAction (M 0) (M 1) (M 2) x (cycleCoord a p h)) =
      ∑ l, M (nextMode (nextMode a)) h l •
        pairAction (M a) (M (nextMode a)) (fun q => x (cycleCoord a q l)) := by
  funext p
  rw [tripleAction_apply, ← Equiv.sum_comp (cycleEquiv a), Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairAction_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro q _
  fin_cases a <;> simp [cycleCoord, nextMode, cycleEquiv] <;> ring

private def exchangeEquiv (s : Bool) : TripleCoord ≃ TripleCoord where
  toFun := exchange s
  invFun := exchange s
  left_inv p := by cases s <;> rfl
  right_inv p := by cases s <;> rfl

private theorem acted_prolongation (M : Mode → SiteMatrix K) (a : Mode) (s : Bool)
    (E : PairSpace K) :
    (prolongation E s).map (tripleAction (M a) (M (nextMode a)) (M (if s then nextMode a else a))) ≤
      prolongation (E.map (pairAction (M a) (M (nextMode a)))) s := by
  let A := M a
  let B := M (nextMode a)
  let C := M (if s then nextMode a else a)
  rintro _ ⟨x, hx, rfl⟩
  constructor
  · intro h
    have he := slice_formula (![A,B,C] : Mode → SiteMatrix K) x 0 h
    change (fun p : PairCoord => tripleAction A B C x (p.1,p.2,h)) ∈ E.map (pairAction A B)
    change (fun p : PairCoord => tripleAction A B C x (p.1,p.2,h)) =
      ∑ l, C h l • pairAction A B (fun q : PairCoord => x (q.1,q.2,l)) at he
    rw [he]
    exact sum_mem fun l _ => smul_mem _ _ ⟨_, hx.1 l, rfl⟩
  · intro p
    rw [tripleAction_apply, tripleAction_apply]
    conv_lhs => rw [← Equiv.sum_comp (exchangeEquiv s)]
    apply Finset.sum_congr rfl
    intro q _
    change _ * x (exchange s q) = _
    rw [hx.2 q]
    cases s <;> simp [exchangeEquiv, exchange, mul_comm, mul_left_comm]

private theorem acted_slices (M : Mode → SiteMatrix K) (E : Mode → PairSpace K)
    (x : TripleCoord → K) (hx : ∀ a h, (fun p => x (cycleCoord a p h)) ∈ E a)
    (a : Mode) (h : Site) : (fun p => tripleAction (M 0) (M 1) (M 2) x (cycleCoord a p h)) ∈
      (E a).map (pairAction (M a) (M (nextMode a))) := by
  rw [slice_formula]
  exact sum_mem fun l _ => smul_mem _ _ ⟨_, hx a l, rfl⟩

private theorem injective_action {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (h : A * A = 1) : Function.Injective A.mulVecLin :=
  (show Function.LeftInverse A.mulVecLin A.mulVecLin by
    intro x; simp only [mulVecLin_apply, mulVec_mulVec, h, one_mulVec]).injective

theorem incidence_action (M : Mode → SiteMatrix K) (hM : ∀ a, M a * M a = 1)
    {T : TripleCoord → K} (hT : tripleAction (M 0) (M 1) (M 2) T = T)
    {E : Mode → PairSpace K} (H : Incidence T E) :
    Incidence T (fun a => (E a).map (pairAction (M a) (M (nextMode a)))) := by
  have h₂ (a b : Mode) : Function.Injective (pairAction (M a) (M b)) :=
    injective_action _ (by rw [← mul_kronecker_mul, hM, hM, one_kronecker_one])
  have h₃ (a b c : Mode) : Function.Injective (tripleAction (M a) (M b) (M c)) :=
    injective_action _ (by rw [← mul_kronecker_mul, ← mul_kronecker_mul,
      hM, hM, hM, one_kronecker_one, one_kronecker_one])
  constructor
  · intro a
    exact (equivMapOfInjective _ (h₂ ..) _).finrank_eq.symm.trans (H.dimension a)
  · intro a h
    simpa only [hT] using acted_slices M E T H.slices a h
  · intro a s
    apply (H.prolong a s).trans
    exact (equivMapOfInjective _ (h₃ a (nextMode a) _) _).finrank_eq.le.trans
      (finrank_mono (acted_prolongation M a s (E a)))
  · apply H.common.trans
    apply (equivMapOfInjective _ (h₃ 0 1 2) _).finrank_eq.le.trans
    apply finrank_mono
    rintro _ ⟨x, hx, rfl⟩ a h
    exact acted_slices M E x hx a h

end OctonionRank.BorderApolarity
