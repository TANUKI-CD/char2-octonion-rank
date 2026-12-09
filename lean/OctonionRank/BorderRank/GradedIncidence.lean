import OctonionRank.BorderRank.Incidence
import OctonionRank.BorderRank.InitialSpace

/-! The incidence conditions survive passage to highest-weight components
when the tensor has a single total weight. -/
namespace OctonionRank.BorderApolarity
open Module Submodule BorderWeights

def pairWeight (w : Mode → Site → ℕ) (a : Mode) (p : PairCoord) :=
  w a p.1 + w (nextMode a) p.2

def tripleWeight (w : Mode → Site → ℕ) (p : TripleCoord) :=
  w 0 p.1 + w 1 p.2.1 + w 2 p.2.2

private theorem cycle_weight (w : Mode → Site → ℕ) (a : Mode) (p : PairCoord) (h : Site) :
    tripleWeight w (cycleCoord a p h) = pairWeight w a p + w (nextMode (nextMode a)) h := by
  fin_cases a <;> simp [pairWeight, tripleWeight, cycleCoord, nextMode] <;> omega

private theorem initial_restrict {K I J : Type*} [Field K] (u : I → ℕ) (w : J → ℕ)
    (U : Submodule K (I → K)) (E : Submodule K (J → K)) (f : J → I) (c : ℕ)
    (hf : ∀ j, u (f j) = w j + c) (h : ∀ x ∈ U, x ∘ f ∈ E) :
    ∀ x ∈ initial u U, x ∘ f ∈ initial w E := by
  intro x hx d
  obtain ⟨y, ⟨hy, hlow⟩, he⟩ := hx (d+c)
  refine ⟨y ∘ f, ⟨h _ hy, fun j hj => hlow _ (by rw [hf]; omega)⟩, ?_⟩
  funext j
  have hj := congrFun he (f j)
  simpa [layer, Function.comp_def, hf] using hj

private theorem initial_homogeneous {K I : Type*} [Field K] (w : I → ℕ)
    {E : Submodule K (I → K)} {x : I → K} (hx : x ∈ E) (D : ℕ)
    (hw : ∀ i, x i ≠ 0 → w i = D) : x ∈ initial w E := by
  intro d
  by_cases hd : d = D
  · subst d
    exact ⟨x, ⟨hx, fun i hi => by by_contra hn; have := hw i hn; omega⟩, rfl⟩
  · have hz : layer w d x = 0 := by
      funext i
      by_cases hn : x i = 0
      · simp [layer, hn]
      · simp [layer, hw i hn, Ne.symm hd]
    rw [hz]; exact zero_mem _

private def prolongedWeight (w : Mode → Site → ℕ) (a : Mode) (s : Bool) (p : TripleCoord) :=
  pairWeight w a (p.1,p.2.1) + w (if s then nextMode a else a) p.2.2

private theorem exchange_weight (w : Mode → Site → ℕ) (a : Mode) (s : Bool) (p : TripleCoord) :
    prolongedWeight w a s (exchange s p) = prolongedWeight w a s p := by
  cases s <;> simp [prolongedWeight, exchange, pairWeight] <;> omega

private theorem initial_prolongation {K : Type*} [Field K] (w : Mode → Site → ℕ)
    (E : PairSpace K) (a : Mode) (s : Bool) :
    initial (prolongedWeight w a s) (prolongation E s) ≤
      prolongation (initial (pairWeight w a) E) s := by
  intro x hx
  constructor
  · intro h
    exact initial_restrict (prolongedWeight w a s) (pairWeight w a) (prolongation E s) E
      (fun p => (p.1, p.2, h)) (w (if s then nextMode a else a) h) (fun _ => rfl) (fun _ hy => hy.1 h) _ hx
  · intro p
    obtain ⟨y, hy, he⟩ := hx (prolongedWeight w a s p)
    have h₁ := congrFun he p
    have h₂ := congrFun he (exchange s p)
    simp [layer, exchange_weight] at h₁ h₂
    exact h₂.symm.trans ((hy.1.2 p).trans h₁)

theorem initial_incidence {K : Type*} [Field K] {T : TripleCoord → K} {E : Mode → PairSpace K}
    (H : Incidence T E) (w : Mode → Site → ℕ) (D : ℕ)
    (hT : ∀ p, T p ≠ 0 → tripleWeight w p = D) :
    Incidence T (fun a => initial (pairWeight w a) (E a)) := by
  constructor
  · exact fun a => (finrank_initial _ _).trans (H.dimension a)
  · intro a h
    apply initial_homogeneous _ (H.slices a h) (D - w (nextMode (nextMode a)) h)
    intro p hp
    have he := hT _ hp
    rw [cycle_weight] at he
    omega
  · intro a s
    exact (H.prolong a s).trans ((finrank_initial (prolongedWeight w a s) _).ge.trans
      (finrank_mono (initial_prolongation w (E a) a s)))
  · apply H.common.trans
    rw [← finrank_initial (tripleWeight w) (tripleIntersection E)]
    apply finrank_mono
    intro x hx a h
    exact initial_restrict (tripleWeight w) (pairWeight w a) (tripleIntersection E) (E a)
      (fun p => cycleCoord a p h) _ (fun p => cycle_weight w a p h) (fun _ hy => hy a h) _ hx

end OctonionRank.BorderApolarity
