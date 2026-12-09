import OctonionRank.LowerBound.SmoothConicGale
import Mathlib.Algebra.CharP.Two

/-! A basis-free second-order Schur obstruction at a null radical input.

`B` and `C` are the opposing coefficient maps of a family of slices `C ∘ D_y ∘ B`, where `D_y`
is the diagonal of the first-mode weights. At the base point the weights are `a`; in direction
`w` they are `α w`. The maps `G0, G1 w, G2 w` are the first three Taylor coefficients of an
adjugate whose products with the slice equal a scalar with no constant or linear term and
quadratic coefficient `n w`. The conclusion is the polarized rank inequality
`rank X0 ≤ 2 rank K0`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z Wd : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  [AddCommGroup Wd] [Module F Wd]

/-- The leading Schur numerator `X0 = -(D B G0 C D)`. -/
def schurLead (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (G0 : Z →ₗ[F] Y) :
    (ι → F) →ₗ[F] (ι → F) :=
  -(termDiagonal a ∘ₗ B ∘ₗ G0 ∘ₗ C ∘ₗ termDiagonal a)

/-- The linear Schur numerator `X1 = -(E B G0 C D + D B G1 C D + D B G0 C E)`. -/
def schurLinear (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e : ι → F)
    (G0 G1 : Z →ₗ[F] Y) : (ι → F) →ₗ[F] (ι → F) :=
  -(termDiagonal e ∘ₗ B ∘ₗ G0 ∘ₗ C ∘ₗ termDiagonal a +
    termDiagonal a ∘ₗ B ∘ₗ G1 ∘ₗ C ∘ₗ termDiagonal a +
    termDiagonal a ∘ₗ B ∘ₗ G0 ∘ₗ C ∘ₗ termDiagonal e)

/-- The quadratic Schur numerator. -/
def schurQuadratic (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e : ι → F)
    (G0 G1 G2 : Z →ₗ[F] Y) (n : F) : (ι → F) →ₗ[F] (ι → F) :=
  n • termDiagonal a -
    (termDiagonal a ∘ₗ B ∘ₗ G2 ∘ₗ C ∘ₗ termDiagonal a +
      termDiagonal e ∘ₗ B ∘ₗ G1 ∘ₗ C ∘ₗ termDiagonal a +
      termDiagonal a ∘ₗ B ∘ₗ G1 ∘ₗ C ∘ₗ termDiagonal e +
      termDiagonal e ∘ₗ B ∘ₗ G0 ∘ₗ C ∘ₗ termDiagonal e)

/-- The constant Gale comparison `K0`: inverse weights from `ker C` to the cokernel of `B`.
Inactive weights have inverse zero. -/
noncomputable def schurComparison (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) :
    LinearMap.ker C →ₗ[F] (ι → F) ⧸ LinearMap.range B :=
  (LinearMap.range B).mkQ ∘ₗ termDiagonal (fun i => (a i)⁻¹) ∘ₗ (LinearMap.ker C).subtype

theorem termDiagonal_apply' (a x : ι → F) (i : ι) : termDiagonal a x i = a i * x i := rfl

theorem termDiagonal_comp (a b : ι → F) :
    termDiagonal a ∘ₗ termDiagonal b = termDiagonal (fun i => a i * b i) := by
  apply LinearMap.ext; intro x; funext i
  change a i * (b i * x i) = a i * b i * x i
  ring

theorem termDiagonal_add (a b : ι → F) :
    termDiagonal (a + b) = termDiagonal a + termDiagonal b := by
  apply LinearMap.ext; intro x; funext i
  change (a i + b i) * x i = a i * x i + b i * x i
  ring

theorem termDiagonal_single (a : ι → F) (j : ι) :
    termDiagonal a (Pi.single j 1) = a j • Pi.single j 1 := by
  funext i
  change a i * (Pi.single j 1 : ι → F) i = a j * (Pi.single j 1 : ι → F) i
  by_cases h : i = j
  · subst h; rfl
  · simp [h]

/-- A vector supported on the inactive coordinates is killed by the base diagonal. -/
theorem termDiagonal_inactive_part (a u : ι → F) :
    termDiagonal a (u - termDiagonal (fun i => (a i)⁻¹ * a i) u) = 0 := by
  funext i
  change a i * (u i - (a i)⁻¹ * a i * u i) = 0
  by_cases h : a i = 0
  · rw [h, zero_mul]
  · field_simp
    ring

open Classical in
theorem inactive_part_eq_sum (a u : ι → F) :
    u - termDiagonal (fun i => (a i)⁻¹ * a i) u =
      ∑ j ∈ Finset.univ.filter (fun j => a j = 0), u j • Pi.single j (1 : F) := by
  funext i
  rw [Finset.sum_apply]
  change u i - (a i)⁻¹ * a i * u i = _
  by_cases h : a i = 0
  · simp [h, Pi.single_apply]
  · simp [h, Pi.single_apply]

@[simp] theorem schurLead_apply (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F)
    (G0 : Z →ₗ[F] Y) (v : ι → F) :
    schurLead B C a G0 v = -termDiagonal a (B (G0 (C (termDiagonal a v)))) := rfl

@[simp] theorem schurLinear_apply (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e : ι → F)
    (G0 G1 : Z →ₗ[F] Y) (v : ι → F) :
    schurLinear B C a e G0 G1 v = -(termDiagonal e (B (G0 (C (termDiagonal a v)))) +
      termDiagonal a (B (G1 (C (termDiagonal a v)))) +
      termDiagonal a (B (G0 (C (termDiagonal e v))))) := rfl

@[simp] theorem schurQuadratic_apply (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e : ι → F)
    (G0 G1 G2 : Z →ₗ[F] Y) (n : F) (v : ι → F) :
    schurQuadratic B C a e G0 G1 G2 n v = n • termDiagonal a v -
      (termDiagonal a (B (G2 (C (termDiagonal a v)))) +
        termDiagonal e (B (G1 (C (termDiagonal a v)))) +
        termDiagonal a (B (G1 (C (termDiagonal e v)))) +
        termDiagonal e (B (G0 (C (termDiagonal e v))))) := rfl

/-- The second-order Schur identity for one direction, assuming the residue conditions at the
inactive labels: either the label has zero coordinate on `ker C`, or the adjugate coefficients
kill its output column in the stated way. -/
theorem schur_second_order_identity
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e : ι → F)
    (G0 G1 G2 : Z →ₗ[F] Y) (n : F)
    (h0 : ∀ z, C (termDiagonal a (B (G0 z))) = 0)
    (h0' : ∀ y, G0 (C (termDiagonal a (B y))) = 0)
    (h1 : ∀ z, C (termDiagonal a (B (G1 z))) + C (termDiagonal e (B (G0 z))) = 0)
    (h1' : ∀ y, G1 (C (termDiagonal a (B y))) + G0 (C (termDiagonal e (B y))) = 0)
    (h2 : ∀ z, C (termDiagonal a (B (G2 z))) + C (termDiagonal e (B (G1 z))) = n • z)
    (h2' : ∀ y, G2 (C (termDiagonal a (B y))) + G1 (C (termDiagonal e (B y))) = n • y)
    (hJ : ∀ j, a j = 0 →
      (G0 (C (Pi.single j 1)) = 0 ∧ termDiagonal a (B (G1 (C (Pi.single j 1)))) = 0) ∨
        ∀ u ∈ LinearMap.ker C, u j = 0) (v : ι → F) :
    schurLead B C a G0 (termDiagonal (fun i => (a i)⁻¹ ^ 3 * e i ^ 2) (schurLead B C a G0 v)) -
      schurLinear B C a e G0 G1 (termDiagonal (fun i => (a i)⁻¹) (schurLinear B C a e G0 G1 v)) =
        n • schurLead B C a G0 v := by
  classical
  set D := termDiagonal a
  set E := termDiagonal e
  set P := termDiagonal (fun i => (a i)⁻¹)
  set Pa := termDiagonal (fun i => (a i)⁻¹ * a i)
  set D1 := termDiagonal (fun i => -((a i)⁻¹ ^ 2 * e i))
  set D2 := termDiagonal (fun i => (a i)⁻¹ ^ 3 * e i ^ 2)
  set X0 := schurLead B C a G0
  set X1 := schurLinear B C a e G0 G1
  set X2 := schurQuadratic B C a e G0 G1 G2 n
  have hC1 : ∀ w, C (X1 w) = 0 := by
    intro w
    simp only [X1, schurLinear_apply, map_neg, map_add]
    rw [h0, add_zero, add_comm, h1, neg_zero]
  have hC2 : ∀ w, C (X2 w) = 0 := by
    intro w
    simp only [X2, schurQuadratic_apply, map_sub, map_add, map_smul]
    have e1 := h2 (C (D w))
    have e2 := h1 (C (E w))
    have e3 : C (D (B (G2 (C (D w))))) + C (E (B (G1 (C (D w))))) +
        C (D (B (G1 (C (E w))))) + C (E (B (G0 (C (E w))))) = n • C (D w) := by
      rw [add_assoc, e2, add_zero, e1]
    rw [e3, sub_self]
  have hB0 : ∀ y, X0 (B y) = 0 := by
    intro y
    change -(D (B (G0 (C (D (B y)))))) = 0
    rw [h0', map_zero, map_zero, neg_zero]
  have hInact : ∀ w, X0 (w - Pa w) = 0 := by
    intro w
    simp only [X0, schurLead_apply, termDiagonal_inactive_part, map_zero, neg_zero, D, Pa]
  have hPa : ∀ w, X0 (Pa w) = X0 w := by
    intro w
    have h := hInact w
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  -- the inactive part of a kernel vector
  have hKerSum : ∀ u ∈ LinearMap.ker C, C (Pa u) =
      -∑ j ∈ Finset.univ.filter (fun j => a j = 0), u j • C (Pi.single j 1) := by
    intro u hu
    have h := inactive_part_eq_sum a u
    have hc := congrArg C h
    rw [map_sub, LinearMap.mem_ker.mp hu, zero_sub, map_sum] at hc
    simp only [map_smul] at hc
    rw [← hc, neg_neg]
  have hF4 : ∀ w, X0 (P (X2 w) + D1 (X1 w) + D2 (X0 w)) = n • X0 w := by
    intro w
    set u1 := B (G2 (C (D w)))
    set u2 := B (G1 (C (D w)))
    set u3 := B (G1 (C (E w)))
    set u4 := B (G0 (C (E w)))
    set u5 := B (G0 (C (D w)))
    have hExp : P (X2 w) + D1 (X1 w) + D2 (X0 w) = n • Pa w - Pa (u1 + u3) := by
      funext i
      simp only [X0, X1, X2, schurLead_apply, schurLinear_apply, schurQuadratic_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, map_add, map_sub,
        map_smul, map_neg]
      simp only [P, D1, D2, Pa, D, E, termDiagonal_apply', Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      by_cases ha : a i = 0
      · simp [ha]
      · field_simp
        ring
    rw [hExp, map_sub, map_smul, hPa, hPa, map_add, show u1 = B (G2 (C (D w))) from rfl,
      show u3 = B (G1 (C (E w))) from rfl, hB0, hB0, add_zero, sub_zero]
  have hF5 : ∀ u ∈ LinearMap.ker C, X0 (P u) = 0 := by
    intro u hu
    have hDP : D (P u) = Pa u := by
      funext i
      simp only [D, P, Pa, termDiagonal_apply']
      ring
    simp only [X0, schurLead_apply]
    rw [hDP, hKerSum u hu, map_neg, map_sum]
    have hz : ∑ j ∈ Finset.univ.filter (fun j => a j = 0), G0 (u j • C (Pi.single j 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rcases hJ j (Finset.mem_filter.mp hj).2 with h | h
      · rw [map_smul, h.1, smul_zero]
      · rw [h u hu, zero_smul, map_zero]
    rw [hz, neg_zero, map_zero, map_zero, neg_zero]
  have hF6 : ∀ u ∈ LinearMap.ker C, X0 (D1 u) + X1 (P u) = 0 := by
    intro u hu
    have hDP : D (P u) = Pa u := by
      funext i
      simp only [D, P, Pa, termDiagonal_apply']
      ring
    have hDD1 : D (D1 u) = -E (P u) := by
      funext i
      simp only [D, D1, E, P, termDiagonal_apply', Pi.neg_apply]
      by_cases ha : a i = 0
      · simp [ha]
      · field_simp
    simp only [X0, X1, schurLead_apply, schurLinear_apply]
    rw [hDD1, hDP, hKerSum u hu]
    have hEP : termDiagonal a (P u) = Pa u := hDP
    have hz1 : G0 (-∑ j ∈ Finset.univ.filter (fun j => a j = 0), u j • C (Pi.single j 1)) = 0 := by
      rw [map_neg, map_sum, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rcases hJ j (Finset.mem_filter.mp hj).2 with h | h
      · rw [map_smul, h.1, smul_zero]
      · rw [h u hu, zero_smul, map_zero]
    have hz2 : D (B (G1 (-∑ j ∈ Finset.univ.filter (fun j => a j = 0),
        u j • C (Pi.single j 1)))) = 0 := by
      rw [map_neg, map_sum, map_neg, map_sum, map_neg, map_sum, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rcases hJ j (Finset.mem_filter.mp hj).2 with h | h
      · rw [map_smul, map_smul, map_smul, h.2, smul_zero]
      · rw [h u hu, zero_smul, map_zero, map_zero, map_zero]
    rw [hz1, hz2]
    simp only [map_neg, map_zero, neg_neg, zero_add, add_zero]
    abel
  have hX1ker : ∀ w, X1 w ∈ LinearMap.ker C := fun w => hC1 w
  have hX2ker : ∀ w, X2 w ∈ LinearMap.ker C := fun w => hC2 w
  have h := hF4 v
  rw [map_add, map_add, hF5 _ (hX2ker v), zero_add,
    eq_neg_of_add_eq_zero_left (hF6 _ (hX1ker v))] at h
  rw [← h]
  abel

theorem schurLinear_add (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a e e' : ι → F)
    (G0 G1 G1' : Z →ₗ[F] Y) :
    schurLinear B C a (e + e') G0 (G1 + G1') =
      schurLinear B C a e G0 G1 + schurLinear B C a e' G0 G1' := by
  apply LinearMap.ext
  intro v
  simp only [schurLinear_apply, LinearMap.add_apply, termDiagonal_add, map_add]
  abel

/-- Rank of a composite through a fixed middle map. -/
theorem finrank_range_comp_three_le {U V₁ V₂ V₃ : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] [AddCommGroup V₃]
    [Module F V₃] [FiniteDimensional F V₂]
    (f : V₂ →ₗ[F] V₃) (k : V₁ →ₗ[F] V₂) (g : U →ₗ[F] V₁) :
    finrank F (LinearMap.range (f ∘ₗ k ∘ₗ g)) ≤ finrank F (LinearMap.range k) := by
  have h1 : LinearMap.range (f ∘ₗ k ∘ₗ g) ≤ (LinearMap.range k).map f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨k (g x), ⟨g x, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

theorem finrank_range_add_le' {U V : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (f g : U →ₗ[F] V) :
    finrank F (LinearMap.range (f + g)) ≤
      finrank F (LinearMap.range f) + finrank F (LinearMap.range g) := by
  have h : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **Polarized second-order Schur obstruction.** For a family of slices `C ∘ D_y ∘ B` with
an adjugate expansion at a base point whose scalar has vanishing constant and linear terms,
the leading Schur numerator has rank at most twice the constant Gale comparison. Inactive
labels need either an opposing input supported on them (`e_j ∈ range B`) together with a
direction where they are active, or a zero coordinate on every vector of `ker C`. -/
theorem schur_polarized_rank_bound [CharP F 2]
    (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) (α : Wd →ₗ[F] (ι → F))
    (G0 : Z →ₗ[F] Y) (G1 : Wd →ₗ[F] (Z →ₗ[F] Y)) (G2 : Wd → (Z →ₗ[F] Y)) (n : Wd → F)
    (h0 : ∀ z, C (termDiagonal a (B (G0 z))) = 0)
    (h0' : ∀ y, G0 (C (termDiagonal a (B y))) = 0)
    (h1 : ∀ w z, C (termDiagonal a (B (G1 w z))) + C (termDiagonal (α w) (B (G0 z))) = 0)
    (h1' : ∀ w y, G1 w (C (termDiagonal a (B y))) + G0 (C (termDiagonal (α w) (B y))) = 0)
    (h2 : ∀ w z, C (termDiagonal a (B (G2 w z))) + C (termDiagonal (α w) (B (G1 w z))) =
      n w • z)
    (h2' : ∀ w y, G2 w (C (termDiagonal a (B y))) + G1 w (C (termDiagonal (α w) (B y))) =
      n w • y)
    (hJ : ∀ j, a j = 0 →
      ((∃ y, B y = Pi.single j 1) ∧ ∃ w, α w j ≠ 0) ∨ ∀ u ∈ LinearMap.ker C, u j = 0)
    (p q : Wd) (hpq : n (p + q) - n p - n q ≠ 0) :
    finrank F (LinearMap.range (schurLead B C a G0)) ≤
      2 * finrank F (LinearMap.range (schurComparison B C a)) := by
  -- residue conditions at the inactive labels, for every direction
  have hRes : ∀ w, ∀ j, a j = 0 →
      (G0 (C (Pi.single j 1)) = 0 ∧ termDiagonal a (B (G1 w (C (Pi.single j 1)))) = 0) ∨
        ∀ u ∈ LinearMap.ker C, u j = 0 := by
    intro w j hj
    rcases hJ j hj with ⟨⟨y, hy⟩, ⟨w₀, hw₀⟩⟩ | h
    · left
      have hDy : termDiagonal a (B y) = 0 := by
        rw [hy, termDiagonal_single, hj, zero_smul]
      have hEy (w' : Wd) : termDiagonal (α w') (B y) = α w' j • Pi.single j 1 := by
        rw [hy, termDiagonal_single]
      have hG0 : G0 (C (Pi.single j 1)) = 0 := by
        have e := h1' w₀ y
        rw [hDy, map_zero, map_zero, zero_add, hEy, map_smul, map_smul] at e
        exact (smul_eq_zero.mp e).resolve_left hw₀
      have hAct (w' : Wd) (hw' : α w' j ≠ 0) :
          termDiagonal a (B (G1 w' (C (Pi.single j 1)))) = 0 := by
        have e := h2' w' y
        rw [hDy, map_zero, map_zero, zero_add, hEy, map_smul, map_smul] at e
        have e' : G1 w' (C (Pi.single j 1)) = (α w' j)⁻¹ • n w' • y := by
          rw [← e, smul_smul, inv_mul_cancel₀ hw', one_smul]
        rw [e', map_smul, map_smul, map_smul, map_smul, hDy, smul_zero, smul_zero]
      refine ⟨hG0, ?_⟩
      by_cases hw : α w j = 0
      · have hs : α (w + w₀) j ≠ 0 := by
          rw [map_add, Pi.add_apply, hw, zero_add]; exact hw₀
        have e1 := hAct _ hs
        have e2 := hAct _ hw₀
        rw [map_add, LinearMap.add_apply, map_add, map_add, e2, add_zero] at e1
        exact e1
      · exact hAct w hw
    · exact Or.inr h
  set X0 := schurLead B C a G0
  set X1 : Wd → (ι → F) →ₗ[F] (ι → F) := fun w => schurLinear B C a (α w) G0 (G1 w)
  set P := termDiagonal (F := F) (fun i => (a i)⁻¹)
  set D2 : Wd → (ι → F) →ₗ[F] (ι → F) := fun w =>
    termDiagonal (fun i => (a i)⁻¹ ^ 3 * α w i ^ 2)
  have hId : ∀ w, X0 ∘ₗ D2 w ∘ₗ X0 - X1 w ∘ₗ P ∘ₗ X1 w = n w • X0 := by
    intro w
    apply LinearMap.ext
    intro v
    exact schur_second_order_identity B C a (α w) G0 (G1 w) (G2 w) (n w) h0 h0' (h1 w) (h1' w)
      (h2 w) (h2' w) (hRes w) v
  have hX1 : X1 (p + q) = X1 p + X1 q := by
    simp only [X1, map_add]
    exact schurLinear_add B C a (α p) (α q) G0 (G1 p) (G1 q)
  have hD2 : D2 (p + q) = D2 p + D2 q := by
    simp only [D2, ← termDiagonal_add]
    congr 1
    funext i
    simp only [map_add, Pi.add_apply, CharTwo.add_sq]
    ring
  set M := X1 p ∘ₗ P ∘ₗ X1 q + X1 q ∘ₗ P ∘ₗ X1 p
  have hPol : (n (p + q) - n p - n q) • X0 = -M := by
    have epq := hId (p + q)
    rw [hX1, hD2] at epq
    apply LinearMap.ext
    intro v
    have ep := LinearMap.congr_fun (hId p) v
    have eq := LinearMap.congr_fun (hId q) v
    have epq' := LinearMap.congr_fun epq v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, map_add] at ep eq epq'
    simp only [M, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.comp_apply]
    rw [sub_smul, sub_smul, ← epq', ← ep, ← eq]
    abel
  have hC1 : ∀ w v, C (X1 w v) = 0 := by
    intro w v
    simp only [X1, schurLinear_apply, map_neg, map_add]
    rw [h0, add_zero, add_comm, h1, neg_zero]
  have hB1 : ∀ w y, X1 w (B y) = 0 := by
    intro w y
    have e := h1' w y
    simp only [X1, schurLinear_apply, h0', map_zero]
    rw [zero_add, ← map_add, ← map_add, e, map_zero, map_zero, neg_zero]
  have hFactor : ∀ w w', X1 w ∘ₗ P ∘ₗ X1 w' =
      ((LinearMap.range B).liftQ (X1 w) (by
        rintro _ ⟨y, rfl⟩; exact hB1 w y)) ∘ₗ schurComparison B C a ∘ₗ
        (LinearMap.codRestrict (LinearMap.ker C) (X1 w') (fun v => hC1 w' v)) := by
    intro w w'
    apply LinearMap.ext
    intro v
    rfl
  have hRank : ∀ w w', finrank F (LinearMap.range (X1 w ∘ₗ P ∘ₗ X1 w')) ≤
      finrank F (LinearMap.range (schurComparison B C a)) := by
    intro w w'
    rw [hFactor]
    exact finrank_range_comp_three_le _ _ _
  have hR : LinearMap.range X0 = LinearMap.range M := by
    rw [← LinearMap.range_smul X0 _ hpq, hPol, LinearMap.range_neg]
  rw [hR]
  have := finrank_range_add_le' (X1 p ∘ₗ P ∘ₗ X1 q) (X1 q ∘ₗ P ∘ₗ X1 p)
  change finrank F (LinearMap.range M) ≤ _ at this
  have h1' := hRank p q
  have h2' := hRank q p
  omega

end OctonionRank
