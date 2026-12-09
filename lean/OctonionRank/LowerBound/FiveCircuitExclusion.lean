import OctonionRank.LowerBound.FiveCircuitAssembly
import OctonionRank.LowerBound.FiveCircuitCollinear

/-! Exclusion of five-label dependences in the first coefficient family of a length-eighteen
decomposition, given the null-pencil bound `ZornFiveCircuitNullPencil`.

`ZornFiveCircuitRadicalSingular F` says that the polar radical of the annihilator of every
dependent five-label set is totally singular. The singular case is proved here in full; the
case of a radical with nonzero norm is reduced to `ZornFiveCircuitNullPencil F`: a totally
singular pencil annihilated by a dependent five-label set is supported on at least ten labels. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- For every dependent set of five first coefficient vectors, every vector of the polar
radical of their common annihilator is null. -/
def ZornFiveCircuitRadicalSingular : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18)),
    E.card = 5 → finrank F (labelSpan (F := F) d.a E) ≠ 5 →
      ∀ r ∈ labelKernel d.a E, (∀ w ∈ labelKernel d.a E, zornPolar r w = 0) → zornNorm r = 0

variable {F} [CharP F 2] [IsAlgClosed F]

/-- **No five-label circuit, singular-radical form.** Given the exclusion of thirteen-label
totally singular four-spaces, the twelve-label bound on totally singular three-spaces, and
the singularity of five-circuit radicals, every five first coefficient vectors are
independent. -/
theorem zorn_no_five_circuit_of_radical_singular (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (hRad : ZornFiveCircuitRadicalSingular F) :
    ZornNoFiveCircuit F := by
  classical
  intro d S hS
  by_contra hne
  obtain ⟨u, v, fr⟩ := five_frame_exists h13 d S hS hne
  exact five_frame_singular_radical_impossible h12 fr fun r hr =>
    hRad d S hS hne r (fr.radical_le hr) (fr.rad r hr)

variable (F) in
/-- Every totally singular pencil inside the annihilator of a dependent five-label set is
supported on at least ten labels (the case of four or five central labels). -/
def ZornFiveCircuitNullPencil : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (P : Submodule F (Vec 8 F)),
    E.card = 5 → finrank F (labelSpan (F := F) d.a E) ≠ 5 → finrank F P = 2 →
      TotallySingular P → P ≤ labelKernel d.a E → 10 ≤ (subspaceSupport d.a P).card

/-- Given the null-pencil bound, radicals of
five-circuit annihilators are totally singular. -/
theorem zorn_five_circuit_radical_singular (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (hPen : ZornFiveCircuitNullPencil F) :
    ZornFiveCircuitRadicalSingular F := by
  classical
  intro d E hE hne r hrW hrad
  by_contra hN
  obtain ⟨u, v, fr⟩ := five_frame_exists h13 d E hE hne
  have hrR : r ∈ pairOrthogonal (labelKernel d.a E) u v :=
    (mem_pairOrthogonal _ _ _ _).mpr ⟨hrW, by rw [zornPolar_symm]; exact hrad u fr.hu,
      by rw [zornPolar_symm]; exact hrad v fr.hv⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := fr.central_pencil_support h12 ⟨r, hrR, hN⟩
  have := hPen d E P hE hne h1 h2 h3
  omega

/-- **No five-label circuit**, given the thirteen- and twelve-label bounds and the null-pencil
residual. -/
theorem zorn_no_five_circuit_of_null_pencil (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (hPen : ZornFiveCircuitNullPencil F) :
    ZornNoFiveCircuit F :=
  zorn_no_five_circuit_of_radical_singular h13 h12 (zorn_five_circuit_radical_singular h13 h12 hPen)

end OctonionRank
