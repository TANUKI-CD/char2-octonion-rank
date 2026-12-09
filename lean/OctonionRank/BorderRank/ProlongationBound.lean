import OctonionRank.BorderRank.Incidence

/-! When one line is added to a pair space, the prolongation can gain at
most one dimension per slice where the new line can occur. The bound uses
only binary linear constraints when the containing spaces are binary. -/
namespace OctonionRank.BorderApolarity
open Module Submodule
variable {K : Type*} [Field K]

def pairSlice (h : Site) : (TripleCoord → K) →ₗ[K] (PairCoord → K) :=
  LinearMap.pi fun p => LinearMap.proj (p.1,p.2,h)

theorem prolongation_mono {B E : PairSpace K} (hBE : B ≤ E) (s : Bool) :
    prolongation B s ≤ prolongation E s := fun _ hx => ⟨fun h => hBE (hx.1 h), hx.2⟩

theorem prolongation_bound {B E : PairSpace K} (s : Bool) (hBE : B ≤ E)
    (hd : finrank K E = finrank K B + 1) (sites : Finset Site)
    (hs : ∀ x ∈ prolongation E s, ∀ h ∉ sites, pairSlice h x ∈ B) :
    finrank K (prolongation E s) ≤ finrank K (prolongation B s) + sites.card := by
  let P := prolongation E s
  let B' := B.submoduleOf E
  let Q := E ⧸ B'
  let sl (h : Site) : P →ₗ[K] E :=
    ((pairSlice h).comp P.subtype).codRestrict E fun x => x.prop.1 h
  let f : P →ₗ[K] (sites → Q) := LinearMap.pi fun h => B'.mkQ.comp (sl h)
  have he : LinearMap.ker f = (prolongation B s).comap P.subtype := by
    ext x
    constructor
    · intro hx
      refine ⟨fun h => ?_, x.prop.2⟩
      by_cases hm : h ∈ sites
      · exact (Submodule.Quotient.mk_eq_zero B').mp (congrFun (LinearMap.mem_ker.mp hx) ⟨h,hm⟩)
      · exact hs x x.prop h hm
    · intro hx
      apply LinearMap.mem_ker.mpr
      funext h
      exact (Submodule.Quotient.mk_eq_zero B').mpr (hx.1 h)
  have hk := (Submodule.comapSubtypeEquivOfLe (prolongation_mono hBE s)).finrank_eq
  have hb := (Submodule.submoduleOfEquivOfLe hBE).finrank_eq
  have hq := B'.finrank_quotient_add_finrank
  have hq' : finrank K Q = 1 := by
    change finrank K Q + finrank K (B.submoduleOf E) = finrank K E at hq
    omega
  have hr := finrank_le (LinearMap.range f)
  let : Module.Free K Q := Module.Free.of_basis (Module.Basis.ofVectorSpace K Q)
  have hc : finrank K (sites → Q) = sites.card := by rw [Module.finrank_pi_fintype]; simp [hq']
  rw [hc] at hr
  have ht := f.finrank_range_add_finrank_ker
  rw [he, hk] at ht
  change finrank K P ≤ _
  omega

theorem prolongation_bound_of_slice_spaces {B E U : PairSpace K} (s : Bool)
    (hBE : B ≤ E) (hEU : E ≤ U) (hd : finrank K E = finrank K B + 1)
    (G : Site → PairSpace K) (hG : ∀ h, B ≤ G h)
    (hs : ∀ x ∈ prolongation U s, ∀ h, pairSlice h x ∈ G h) :
    ∃ sites : Finset Site, (∀ h ∈ sites, E ≤ G h) ∧
      finrank K (prolongation E s) ≤ finrank K (prolongation B s) + sites.card := by
  classical
  let S := Finset.univ.filter fun h => E ≤ G h
  refine ⟨S, fun _ hh => (Finset.mem_filter.mp hh).2, prolongation_bound s hBE hd S ?_⟩
  intro x hx h hh
  have hn : ¬ E ≤ G h := fun e => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
  have hlt : E ⊓ G h < E := lt_of_le_of_ne inf_le_left fun e => hn (e ▸ inf_le_right)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have he : B = E ⊓ G h := Submodule.eq_of_le_of_finrank_le (le_inf hBE (hG h)) (by omega)
  rw [he]
  exact ⟨hx.1 h, hs x (prolongation_mono hEU s hx) h⟩

end OctonionRank.BorderApolarity
