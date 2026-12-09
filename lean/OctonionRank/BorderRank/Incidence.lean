import OctonionRank.BorderRank.GenericTerms
import OctonionRank.BorderRank.SubspaceLimit

/-! Pair spaces, their two symmetric prolongations, and their common triple
intersection. These are necessary conditions for membership in the fifteenth
secant cone, over a residue field extending the coefficient field. -/
namespace OctonionRank.BorderApolarity
open Module Submodule IsLocalRing BorderLimit

abbrev PairCoord := Site × Site
abbrev TripleCoord := Site × Site × Site
abbrev PairSpace (K : Type*) [Field K] := Submodule K (PairCoord → K)
abbrev TripleSpace (K : Type*) [Field K] := Submodule K (TripleCoord → K)

def nextMode : Mode → Mode := ![1, 2, 0]
def cycleCoord (a : Mode) (p : PairCoord) (h : Site) : TripleCoord :=
  ![(p.1,p.2,h), (h,p.1,p.2), (p.2,h,p.1)] a

def exchange (second : Bool) (p : TripleCoord) : TripleCoord :=
  if second then (p.1, p.2.2, p.2.1) else (p.2.2, p.2.1, p.1)

/-- The third factor repeats the first or the second factor of the pair.
Symmetry of the resulting array describes the kernel of the wedge map,
including in characteristic two. -/
def prolongation {K : Type*} [Field K] (E : PairSpace K) (second : Bool) : TripleSpace K where
  carrier := {v | (∀ h, (fun p : PairCoord => v (p.1, p.2, h)) ∈ E) ∧
    ∀ p, v (exchange second p) = v p}
  zero_mem' := ⟨fun _ => E.zero_mem, fun _ => rfl⟩
  add_mem' := fun x y => ⟨fun h => E.add_mem (x.1 h) (y.1 h),
    fun p => congrArg₂ (· + ·) (x.2 p) (y.2 p)⟩
  smul_mem' := fun c _ x => ⟨fun h => E.smul_mem c (x.1 h),
    fun p => congrArg (c * ·) (x.2 p)⟩

def tripleIntersection {K : Type*} [Field K] (E : Mode → PairSpace K) : TripleSpace K where
  carrier := {v | ∀ a h, (fun p => v (cycleCoord a p h)) ∈ E a}
  zero_mem' := fun a _ => (E a).zero_mem
  add_mem' := fun x y a h => (E a).add_mem (x a h) (y a h)
  smul_mem' := fun c _ x a h => (E a).smul_mem c (x a h)

structure Incidence {K : Type*} [Field K] (T : TripleCoord → K) (E : Mode → PairSpace K) : Prop where
  dimension : ∀ a, finrank K (E a) = 15
  slices : ∀ a h, (fun p => T (cycleCoord a p h)) ∈ E a
  prolong : ∀ a s, 15 ≤ finrank K (prolongation (E a) s)
  common : 15 ≤ finrank K (tripleIntersection E)

private def pairSpan {K : Type*} [Field K] (v : Mode → Label → Site → K) (a : Mode) : PairSpace K :=
  span K (Set.range (pairTerm v a (nextMode a)))

private theorem pure_in_span {K : Type*} [Field K] (v : Mode → Label → Site → K) (a : Mode)
    (t : Label) : pairTerm v a (nextMode a) t ∈ pairSpan v a := subset_span ⟨_, rfl⟩

private theorem slice_term {K : Type*} [Field K] (v : Mode → Label → Site → K)
    (a : Mode) (h : Site) (t : Label) :
    (fun p => tripleTerm v 0 1 2 t (cycleCoord a p h)) ∈ pairSpan v a := by
  have he : (fun p => tripleTerm v 0 1 2 t (cycleCoord a p h)) =
      (v (nextMode (nextMode a)) t h) • pairTerm v a (nextMode a) t := by
    funext p
    fin_cases a <;> simp [nextMode, cycleCoord, pairTerm, tripleTerm] <;> ring
  exact he ▸ (pairSpan v a).smul_mem _ (pure_in_span v a t)

private theorem generic_incidence (F : Type*) [Field F] :
    Incidence (fun p => algebraMap (ParameterRing F) (GenericField F) (genericDecomposition 8 8 8 15 p))
      (pairSpan (coefficient F)) := by
  let K := GenericField F
  let v := coefficient F
  have hn (a : Mode) : a ≠ nextMode a := by fin_cases a <;> decide
  constructor
  · intro a
    exact finrank_span_eq_card (independent_pair F (hn a))
  · intro a h
    have he : (fun p => algebraMap (ParameterRing F) K
        (genericDecomposition 8 8 8 15 (cycleCoord a p h))) =
        ∑ t, fun p => tripleTerm v 0 1 2 t (cycleCoord a p h) := by
      funext p
      simp only [Finset.sum_apply]
      obtain ⟨i,j,k⟩ := cycleCoord a p h
      exact generic_sum F i j k
    rw [he]
    exact sum_mem fun t _ => slice_term v a h t
  · intro a s
    let b := nextMode a
    let c := if s then b else a
    have hle : span K (Set.range (tripleTerm v a b c)) ≤ prolongation (pairSpan v a) s := by
      apply span_le.mpr
      rintro _ ⟨t, rfl⟩
      constructor
      · intro h
        have he : (fun p : PairCoord => tripleTerm v a b c t (p.1, p.2, h)) =
            (v c t h) • pairTerm v a b t := by
          funext p; simp [pairTerm, tripleTerm, mul_comm]
        exact he ▸ (pairSpan v a).smul_mem _ (pure_in_span v a t)
      · intro p
        cases s <;> simp [c, exchange, tripleTerm] <;> ring
    exact (finrank_span_eq_card (independent_triple F (hn a) c)).ge.trans (finrank_mono hle)
  · have hle : span K (Set.range (tripleTerm v 0 1 2)) ≤ tripleIntersection (pairSpan v) := by
      apply span_le.mpr
      rintro _ ⟨t, rfl⟩ a h
      exact slice_term v a h t
    exact (finrank_span_eq_card (independent_triple F (a := 0) (b := 1) (by decide) 2)).ge.trans
      (finrank_mono hle)

private theorem reduce_prolongation {K : Type*} [Field K] (V : ValuationSubring K)
    (E : PairSpace K) (s : Bool) :
    reduction V (prolongation E s) ≤ prolongation (reduction V E) s := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun h => ⟨fun p => x (p.1, p.2, h), hx.1 h, rfl⟩, fun p => ?_⟩
  exact congrArg (residue V) (Subtype.ext (hx.2 p))

private theorem reduce_intersection {K : Type*} [Field K] (V : ValuationSubring K)
    (E : Mode → PairSpace K) :
    reduction V (tripleIntersection E) ≤ tripleIntersection (fun a => reduction V (E a)) := by
  rintro _ ⟨x, hx, rfl⟩ a h
  exact ⟨fun p => x (cycleCoord a p h), hx a h, rfl⟩

/-- Border rank at most fifteen supplies three fifteen-planes with the
incidence properties, possibly after extending the ground field. -/
theorem incidence_of_borderRankLE {F : Type*} [Field F] {T : Tensor 8 8 8 F}
    (h : BorderRankLE T 15) :
    ∃ (V : ValuationSubring (GenericField F)) (φ : F →+* ResidueField V)
      (E : Mode → PairSpace (ResidueField V)), Incidence (fun p => φ (tensorCoordinates T p)) E := by
  obtain ⟨V, φ, q, hq, hs⟩ := borderRankLE_valuative h
  let P := pairSpan (coefficient F)
  have G := generic_incidence F
  refine ⟨V, φ, fun a => reduction V (P a), fun a => (finrank_reduction V _).trans (G.dimension a),
    ?_, ?_, ?_⟩
  · intro a h
    refine ⟨fun p => q (cycleCoord a p h), ?_, funext fun p => hs _⟩
    simpa only [hq] using G.slices a h
  · intro a s
    exact (G.prolong a s).trans ((finrank_reduction V _).ge.trans
      (finrank_mono (reduce_prolongation V (P a) s)))
  · exact G.common.trans ((finrank_reduction V _).ge.trans (finrank_mono (reduce_intersection V P)))

end OctonionRank.BorderApolarity
