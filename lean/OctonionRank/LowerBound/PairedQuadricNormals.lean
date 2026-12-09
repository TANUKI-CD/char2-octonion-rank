import OctonionRank.LowerBound.PairedQuadricPfaffian

/-! Normals of a four-dimensional space of alternating matrices for the Pfaffian polar
pairing, an isotropic normal, and completion of a wedge to a basis. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The alternating matrix with given coordinates `(01,02,03,12,13,23)`. -/
def coordsToAlt (u : Fin 6 → F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, u 0, u 1, u 2; u 0, 0, u 3, u 4; u 1, u 3, 0, u 5; u 2, u 4, u 5, 0]

theorem coordsToAlt_isAlt (u : Fin 6 → F) : IsAltMatrix (coordsToAlt u) :=
  ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

theorem coordsToAlt_pfCoordinates {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    coordsToAlt (pfCoordinates M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coordsToAlt, pfCoordinates, hM.1] <;> exact hM.2 _ _

theorem pfCoordinates_coordsToAlt (u : Fin 6 → F) : pfCoordinates (coordsToAlt u) = u := by
  funext k; fin_cases k <;> rfl

theorem coordsToAlt_add (u v : Fin 6 → F) : coordsToAlt (u + v) = coordsToAlt u + coordsToAlt v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToAlt]

theorem coordsToAlt_smul (c : F) (u : Fin 6 → F) : coordsToAlt (c • u) = c • coordsToAlt u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToAlt]

theorem pfPolarForm_coords (M N : Matrix (Fin 4) (Fin 4) F) :
    pfPolarForm (pfCoordinates M) (pfCoordinates N) = pfPolar M N := by
  simp [pfPolarForm, pfCoordinates, pfPolar]

theorem pfPolar_add_left (M M' N : Matrix (Fin 4) (Fin 4) F) :
    pfPolar (M + M') N = pfPolar M N + pfPolar M' N := by
  simp only [pfPolar, Matrix.add_apply]; ring

/-- Two independent alternating normals of a four-dimensional space of alternating
matrices. -/
theorem exists_normals [CharP F 2] (U : Submodule F (Matrix (Fin 4) (Fin 4) F))
    (hU : U ≤ altSubmodule F) (h4 : finrank F U = 4) :
    ∃ N₁ N₂ : Matrix (Fin 4) (Fin 4) F, IsAltMatrix N₁ ∧ IsAltMatrix N₂ ∧
      (∀ a b : F, a • N₁ + b • N₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ M ∈ U, pfPolar N₁ M = 0 ∧ pfPolar N₂ M = 0 := by
  let f := (pfCoordinates (F := F)).domRestrict U
  have hinj : Function.Injective f := by
    intro M N h
    apply Subtype.ext
    rw [← coordsToAlt_pfCoordinates (hU M.2), ← coordsToAlt_pfCoordinates (hU N.2)]
    exact congrArg coordsToAlt h
  have hUc : finrank F (LinearMap.range f) = 4 := by rw [LinearMap.finrank_range_of_inj hinj, h4]
  let Up := (pfPolarForm (F := F)).orthogonal (LinearMap.range f)
  have hUp : finrank F Up = 2 := by
    rw [LinearMap.BilinForm.finrank_orthogonal pfPolarForm_nondegenerate, hUc]; simp
  let b := Module.finBasisOfFinrankEq F Up hUp
  refine ⟨coordsToAlt (b 0 : Fin 6 → F), coordsToAlt (b 1 : Fin 6 → F), coordsToAlt_isAlt _,
    coordsToAlt_isAlt _, fun x y hxy => ?_, fun M hM => ?_⟩
  · have h1 : x • (b 0 : Fin 6 → F) + y • (b 1 : Fin 6 → F) = 0 := by
      have := congrArg pfCoordinates hxy
      rw [← coordsToAlt_smul, ← coordsToAlt_smul, ← coordsToAlt_add,
        pfCoordinates_coordsToAlt] at this
      rw [this]; exact LinearMap.map_zero _
    have h2 : x • b 0 + y • b 1 = 0 := Subtype.ext (by simpa using h1)
    have := Fintype.linearIndependent_iff.mp b.linearIndependent ![x, y] (by
      simpa [Fin.sum_univ_two] using h2)
    exact ⟨this 0, this 1⟩
  · have hmem : pfCoordinates M ∈ LinearMap.range f := ⟨⟨M, hM⟩, rfl⟩
    have ho (i : Fin 2) : pfPolar (coordsToAlt (b i : Fin 6 → F)) M = 0 := by
      have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp (b i).2) _ hmem
      rw [pfPolar_comm, ← pfPolarForm_coords, pfCoordinates_coordsToAlt]
      exact h
    exact ⟨ho 0, ho 1⟩

/-- A nonzero wedge can be completed to a basis. -/
theorem exists_wedge_completion [CharP F 2] (a b : Vec 4 F)
    (hne : RegularSide.polarPart (dyadMatrix a b) ≠ 0) :
    ∃ c d : Vec 4 F, (Matrix.of ![a, b, c, d]).det ≠ 0 := by
  set P := RegularSide.polarPart (dyadMatrix a b) with hP
  have hPalt : IsAltMatrix P := polarPart_dyadMatrix_isAlt a b
  have hij : P 0 1 ≠ 0 ∨ P 0 2 ≠ 0 ∨ P 0 3 ≠ 0 ∨ P 1 2 ≠ 0 ∨ P 1 3 ≠ 0 ∨ P 2 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [← coordsToAlt_pfCoordinates hPalt]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordsToAlt, pfCoordinates, h.1, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  have key (c d : Vec 4 F) : (Matrix.of ![a, b, c, d]).det =
      pfPolar P (RegularSide.polarPart (dyadMatrix c d)) := by
    rw [hP, pfPolar_wedge_det]
  rcases hij with h | h | h | h | h | h
  · exact ⟨Pi.single 2 1, Pi.single 3 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩
  · exact ⟨Pi.single 1 1, Pi.single 3 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩
  · exact ⟨Pi.single 1 1, Pi.single 2 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩
  · exact ⟨Pi.single 0 1, Pi.single 3 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩
  · exact ⟨Pi.single 0 1, Pi.single 2 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩
  · exact ⟨Pi.single 0 1, Pi.single 1 1, by rw [key]; simpa [pfPolar, polarPart_dyadMatrix]⟩

end OctonionRank
