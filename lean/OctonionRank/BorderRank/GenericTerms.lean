import OctonionRank.BorderRank.Specialization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Generic pair products and triple products for fifteen labels in three
eight-dimensional factors. An explicit specialization of the variables makes
one minor of each required family an identity matrix. -/
namespace OctonionRank.BorderApolarity
open MvPolynomial

abbrev Site := Fin 8
abbrev Label := Fin 15
abbrev Mode := Fin 3
abbrev ParameterRing (F : Type*) [Field F] := SecantParameterRing F 8 8 8 15
abbrev GenericField (F : Type*) [Field F] := FractionRing (ParameterRing F)

private def coordinate (m : Mode) (i : Site) : Site ⊕ Site ⊕ Site :=
  (![Sum.inl i, Sum.inr (Sum.inl i), Sum.inr (Sum.inr i)] : Fin 3 → _) m

private noncomputable def indeterminate {F : Type*} [Field F] (a : Mode) (t : Label) (i : Site) :
    ParameterRing F := X (t, coordinate a i)

noncomputable def coefficient (F : Type*) [Field F] (a : Mode) (t : Label) (i : Site) :
    GenericField F := algebraMap (ParameterRing F) _ (indeterminate a t i)

def pairTerm {R : Type*} [CommRing R] (v : Mode → Label → Site → R)
    (a b : Mode) (t : Label) (p : Site × Site) := v a t p.1 * v b t p.2

def tripleTerm {R : Type*} [CommRing R] (v : Mode → Label → Site → R)
    (a b c : Mode) (t : Label) (p : Site × Site × Site) :=
  v a t p.1 * v b t p.2.1 * v c t p.2.2

private def position (a : Mode) (t : Label) : Site :=
  (![⟨t.val / 8, by omega⟩, ⟨t.val % 8, by omega⟩,
    ⟨(t.val / 8 + t.val) % 8, by omega⟩] : Fin 3 → Site) a

private theorem position_separates : ∀ (a b : Mode), a ≠ b → ∀ t s : Label,
    position a t = position a s → position b t = position b s → t = s := by decide

private def specialize {F : Type*} [Field F] : ParameterRing F →+* F :=
  MvPolynomial.eval fun (t, x) => match x with
    | .inl i => if i = position 0 t then 1 else 0
    | .inr (.inl i) => if i = position 1 t then 1 else 0
    | .inr (.inr i) => if i = position 2 t then 1 else 0

private theorem specialize_variable {F : Type*} [Field F] (a : Mode) (t : Label) (i : Site) :
    specialize (indeterminate a t i : ParameterRing F) = if i = position a t then 1 else 0 := by
  fin_cases a <;> simp [specialize, indeterminate, coordinate]

private theorem independent_of_specialization {F R L I : Type*} [Field F] [CommRing R] [Field L]
    (f : R →+* F) (g : R →+* L) (hg : Function.Injective g)
    (v : Label → I → R) (p : Label → I)
    (h : ∀ t s, f (v t (p s)) = if t = s then 1 else 0) :
    LinearIndependent L (fun t i => g (v t i)) := by
  classical
  let M : Matrix Label Label R := fun t s => v t (p s)
  have he : M.map f = 1 := by
    ext t s
    exact (h t s).trans Matrix.one_apply.symm
  have hn : M.det ≠ 0 := by
    intro hz
    have eq := f.map_det M
    rw [show f.mapMatrix M = 1 from he, Matrix.det_one, hz, map_zero] at eq
    exact zero_ne_one eq
  have hl : (M.map g).det ≠ 0 := by
    change (g.mapMatrix M).det ≠ 0
    rw [← g.map_det]
    exact fun hz => hn (hg (hz.trans (map_zero g).symm))
  let restrict : (I → L) →ₗ[L] (Label → L) := LinearMap.pi fun t => LinearMap.proj (p t)
  exact LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero hl)

theorem independent_pair (F : Type*) [Field F] {a b : Mode} (hab : a ≠ b) :
    LinearIndependent (GenericField F) (pairTerm (coefficient F) a b) := by
  let g := algebraMap (ParameterRing F) (GenericField F)
  have he : pairTerm (coefficient F) a b = fun t p =>
      g (pairTerm indeterminate a b t p) := by funext t p; exact (map_mul ..).symm
  rw [he]
  apply independent_of_specialization specialize g (IsFractionRing.injective _ _) _
    (fun t => (position a t, position b t))
  intro t s
  by_cases h : t = s
  · subst s; simp [pairTerm, specialize_variable]
  · have hs := position_separates a b hab s t
    by_cases ha : position a s = position a t
    · have hb : position b s ≠ position b t := fun e => h (hs ha e).symm
      simp [pairTerm, specialize_variable, h, hb]
    · simp [pairTerm, specialize_variable, h, ha]

theorem independent_triple (F : Type*) [Field F] {a b : Mode} (hab : a ≠ b) (c : Mode) :
    LinearIndependent (GenericField F) (tripleTerm (coefficient F) a b c) := by
  let g := algebraMap (ParameterRing F) (GenericField F)
  have he : tripleTerm (coefficient F) a b c = fun t p =>
      g (tripleTerm indeterminate a b c t p) := by funext t p; simp [tripleTerm, coefficient, g]
  rw [he]
  apply independent_of_specialization specialize g (IsFractionRing.injective _ _) _
    (fun t => (position a t, position b t, position c t))
  intro t s
  by_cases h : t = s
  · subst s; simp [tripleTerm, specialize_variable]
  · have hs := position_separates a b hab s t
    by_cases ha : position a s = position a t
    · have hb : position b s ≠ position b t := fun e => h (hs ha e).symm
      simp [tripleTerm, specialize_variable, h, hb]
    · simp [tripleTerm, specialize_variable, h, ha]

theorem generic_sum (F : Type*) [Field F] (i j k : Site) :
    algebraMap (ParameterRing F) (GenericField F)
      (genericDecomposition 8 8 8 15 (i, j, k)) =
      ∑ t, tripleTerm (coefficient F) 0 1 2 t (i, j, k) := by
  simp [genericDecomposition, tripleTerm, coefficient, indeterminate, coordinate]

end OctonionRank.BorderApolarity
