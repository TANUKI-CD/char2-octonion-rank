import OctonionRank.LowerBound.PlaneRestriction

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

def zornCommonRightKernel (p q : Vec 8 F) : Submodule F (Vec 8 F) :=
  (zornLeft p).ker ⊓ (zornLeft q).ker

def zornPencilImage (p q : Vec 8 F) : Submodule F (Vec 8 F) :=
  (zornLeft p).range ⊔ (zornLeft q).range

def zornProductsOnRight (Y : Submodule F (Vec 8 F)) : Set (Vec 8 F) :=
  {w | ∃ x y, y ∈ Y ∧ zorn x y = w}

def zornCanonicalPencilKernelColumns : Vec 2 F →ₗ[F] Vec 8 F where
  toFun t := ![0, 0, 0, 0, 0, t 0, t 1, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def zornCanonicalPencilImageColumns : Vec 6 F →ₗ[F] Vec 8 F where
  toFun t := ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

theorem zornCanonicalPencilKernel (y : Vec 8 F) :
    y ∈ zornCommonRightKernel (Pi.single 0 1) (Pi.single 1 1) ↔
      y ∈ zornCanonicalPencilKernelColumns.range := by
  constructor
  · rintro ⟨hp, hq⟩
    change zorn (Pi.single 0 1) y = 0 at hp
    change zorn (Pi.single 1 1) y = 0 at hq
    have h0 : y 0 = 0 := by simpa [zorn] using congrFun hp 0
    have h1 : y 1 = 0 := by simpa [zorn] using congrFun hp 1
    have h2 : y 2 = 0 := by simpa [zorn] using congrFun hp 2
    have h3 : y 3 = 0 := by simpa [zorn] using congrFun hp 3
    have h4 : y 4 = 0 := by simpa [zorn] using congrFun hq 0
    have h7 : y 7 = 0 := by simpa [zorn] using congrFun hq 1
    refine ⟨![y 5, y 6], ?_⟩
    funext i
    fin_cases i <;> simp [zornCanonicalPencilKernelColumns, h0, h1, h2, h3, h4, h7]
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · change zorn (Pi.single 0 1) (zornCanonicalPencilKernelColumns t) = 0
      funext i
      fin_cases i <;> simp [zornCanonicalPencilKernelColumns, zorn]
    · change zorn (Pi.single 1 1) (zornCanonicalPencilKernelColumns t) = 0
      funext i
      fin_cases i <;> simp [zornCanonicalPencilKernelColumns, zorn]

theorem zornCanonicalPencilImage_mem (x : Vec 8 F) :
    x ∈ zornCanonicalPencilImageColumns.range ↔ x 4 = 0 ∧ x 7 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h4,h7⟩
    refine ⟨![x 0, x 1, x 2, x 3, x 5, x 6], ?_⟩
    funext i
    fin_cases i <;> simp [zornCanonicalPencilImageColumns, h4, h7]

theorem zornCanonicalPencil_image_basis
    (U : Submodule F (Vec 8 F))
    (h0 : Pi.single 0 1 ∈ U) (h1 : Pi.single 1 1 ∈ U)
    (h2 : Pi.single 2 1 ∈ U) (h3 : Pi.single 3 1 ∈ U)
    (h5 : Pi.single 5 1 ∈ U) (h6 : Pi.single 6 1 ∈ U) :
    zornCanonicalPencilImageColumns.range ≤ U := by
  classical
  rintro _ ⟨t, rfl⟩
  have ht : zornCanonicalPencilImageColumns t =
      t 0 • (Pi.single 0 1 : Vec 8 F) + t 1 • (Pi.single 1 1 : Vec 8 F) +
      t 2 • (Pi.single 2 1 : Vec 8 F) + t 3 • (Pi.single 3 1 : Vec 8 F) +
      t 4 • (Pi.single 5 1 : Vec 8 F) + t 5 • (Pi.single 6 1 : Vec 8 F) := by
    funext i
    fin_cases i <;> simp [zornCanonicalPencilImageColumns]
  rw [ht]
  exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem
    (U.smul_mem _ h0) (U.smul_mem _ h1)) (U.smul_mem _ h2)) (U.smul_mem _ h3))
      (U.smul_mem _ h5)) (U.smul_mem _ h6)

theorem zornCanonicalPencilImage :
    zornPencilImage (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1) =
      zornCanonicalPencilImageColumns.range := by
  let Z := zornPencilImage (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1)
  change Z = _
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨t, rfl⟩
      apply (zornCanonicalPencilImage_mem _).mpr
      simp [zornLeft, zorn]
    · rintro _ ⟨t, rfl⟩
      apply (zornCanonicalPencilImage_mem _).mpr
      simp [zornLeft, zorn]
  · apply zornCanonicalPencil_image_basis Z
    · exact (show (zornLeft (Pi.single 0 1 : Vec 8 F)).range ≤ Z from le_sup_left)
        ⟨Pi.single 0 1, by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩
    · exact (show (zornLeft (Pi.single 0 1 : Vec 8 F)).range ≤ Z from le_sup_left)
        ⟨Pi.single 1 1, by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩
    · exact (show (zornLeft (Pi.single 0 1 : Vec 8 F)).range ≤ Z from le_sup_left)
        ⟨Pi.single 2 1, by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩
    · exact (show (zornLeft (Pi.single 0 1 : Vec 8 F)).range ≤ Z from le_sup_left)
        ⟨Pi.single 3 1, by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩
    · exact (show (zornLeft (Pi.single 1 1 : Vec 8 F)).range ≤ Z from le_sup_right)
        ⟨Pi.single 3 (-1), by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩
    · exact (show (zornLeft (Pi.single 1 1 : Vec 8 F)).range ≤ Z from le_sup_right)
        ⟨Pi.single 2 1, by funext i; fin_cases i <;> simp [zornLeft, zorn]⟩

theorem zornCanonicalPencil_productsOnRight :
    Submodule.span F (zornProductsOnRight
      (zornCommonRightKernel (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1))) =
      zornCanonicalPencilImageColumns.range := by
  classical
  let U := Submodule.span F (zornProductsOnRight
    (zornCommonRightKernel (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1)))
  change U = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := (zornCanonicalPencilKernel y).mp hy
    apply (zornCanonicalPencilImage_mem _).mpr
    simp [zornCanonicalPencilKernelColumns, zorn]
  · have hy5 : Pi.single 5 1 ∈ zornCommonRightKernel (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1) := by
      apply (zornCanonicalPencilKernel _).mpr
      exact ⟨![1,0], by funext i; fin_cases i <;> simp [zornCanonicalPencilKernelColumns]⟩
    have hy6 : Pi.single 6 1 ∈ zornCommonRightKernel (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1) := by
      apply (zornCanonicalPencilKernel _).mpr
      exact ⟨![0,1], by funext i; fin_cases i <;> simp [zornCanonicalPencilKernelColumns]⟩
    apply zornCanonicalPencil_image_basis U <;> apply Submodule.subset_span
    · exact ⟨Pi.single 2 1, Pi.single 5 1, hy5, by funext i; fin_cases i <;> simp [zorn]⟩
    · exact ⟨Pi.single 6 1, Pi.single 5 1, hy5, by funext i; fin_cases i <;> simp [zorn]⟩
    · exact ⟨Pi.single 4 1, Pi.single 6 1, hy6, by funext i; fin_cases i <;> simp [zorn]⟩
    · exact ⟨Pi.single 4 (-1), Pi.single 5 1, hy5, by funext i; fin_cases i <;> simp [zorn]⟩
    · exact ⟨Pi.single 7 1, Pi.single 5 1, hy5, by funext i; fin_cases i <;> simp [zorn]⟩
    · exact ⟨Pi.single 7 1, Pi.single 6 1, hy6, by funext i; fin_cases i <;> simp [zorn]⟩

theorem zornAutotopy_map_commonRightKernel (g : ZornAutotopy F) (p q : Vec 8 F) :
    (zornCommonRightKernel p q).map g.second.toLinearMap =
      zornCommonRightKernel (g.first p) (g.first q) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    change zorn p x = 0 at hx
    change zorn q x = 0 at hy
    change zorn (g.first p) (g.second x) = 0 ∧ zorn (g.first q) (g.second x) = 0
    rw [g.law, g.law, hx, hy, map_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    let x := g.second.symm y
    have hxy : g.second x = y := g.second.apply_symm_apply y
    refine ⟨x, ⟨?_, ?_⟩, hxy⟩
    · apply g.output.injective
      change g.output (zorn p x) = g.output 0
      rw [← g.law, hxy, map_zero]
      exact h.1
    · apply g.output.injective
      change g.output (zorn q x) = g.output 0
      rw [← g.law, hxy, map_zero]
      exact h.2

theorem zornAutotopy_map_pencilImage (g : ZornAutotopy F) (p q : Vec 8 F) :
    (zornPencilImage p q).map g.output.toLinearMap =
      zornPencilImage (g.first p) (g.first q) := by
  have h (a : Vec 8 F) : (zornLeft a).range.map g.output.toLinearMap =
      (zornLeft (g.first a)).range := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨g.second t, g.law a t⟩
    · rintro ⟨t, rfl⟩
      let s := g.second.symm t
      refine ⟨zorn a s, ⟨s,rfl⟩, ?_⟩
      change g.output (zorn a s) = zorn (g.first a) t
      rw [← g.law, g.second.apply_symm_apply]
  rw [zornPencilImage, Submodule.map_sup, h, h]
  rfl

theorem zornAutotopy_map_productsOnRight (g : ZornAutotopy F) (Y : Submodule F (Vec 8 F)) :
    (Submodule.span F (zornProductsOnRight Y)).map g.output.toLinearMap =
      Submodule.span F (zornProductsOnRight (Y.map g.second.toLinearMap)) := by
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩
    exact ⟨g.first x, g.second y, ⟨y,hy,rfl⟩, g.law x y⟩
  · rintro ⟨x, _, ⟨y, hy, rfl⟩, rfl⟩
    let t := g.first.symm x
    refine ⟨zorn t y, ⟨t,y,hy,rfl⟩, ?_⟩
    change g.output (zorn t y) = _
    rw [← g.law, g.first.apply_symm_apply]
    rfl

theorem zorn_null_pencil_geometry [Infinite F] {p q : Vec 8 F}
    (hp : p ≠ 0) (hind : ∀ s : F, q ≠ s • p)
    (hpn : zornNorm p = 0) (hqn : zornNorm q = 0) (hpq : zornPolar p q = 0) :
    finrank F (zornCommonRightKernel p q) = 2 ∧ finrank F (zornPencilImage p q) = 6 ∧
      Submodule.span F (zornProductsOnRight (zornCommonRightKernel p q)) = zornPencilImage p q := by
  obtain ⟨P, hP, hQ⟩ := zorn_quadFrame_of_two_orthogonal_nulls hp hind hpn hqn hpq
  obtain ⟨g, hgP, _, hgQ, _⟩ := zorn_autotopy_maps_quad_frame zornStandardQuadFrame P
  change g.first (Pi.single 0 1) = P.u₁ at hgP
  change g.first (Pi.single 1 1) = P.u₂ at hgQ
  rw [hP] at hgP
  rw [hQ] at hgQ
  have hY := zornAutotopy_map_commonRightKernel g (Pi.single 0 1) (Pi.single 1 1)
  have hV := zornAutotopy_map_pencilImage g (Pi.single 0 1) (Pi.single 1 1)
  rw [hgP, hgQ] at hY hV
  have hK : zornCommonRightKernel (Pi.single 0 1 : Vec 8 F) (Pi.single 1 1) =
      zornCanonicalPencilKernelColumns.range := Submodule.ext zornCanonicalPencilKernel
  refine ⟨?_, ?_, ?_⟩
  · rw [← hY, ← (Submodule.equivMapOfInjective g.second.toLinearMap g.second.injective _).finrank_eq, hK]
    have hi : Function.Injective (zornCanonicalPencilKernelColumns (F := F)) := by
      intro x y h
      funext i
      fin_cases i
      · exact congrFun h 5
      · exact congrFun h 6
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Module.finrank_fintype_fun_eq_card]
  · rw [← hV, ← (Submodule.equivMapOfInjective g.output.toLinearMap g.output.injective _).finrank_eq,
      zornCanonicalPencilImage]
    have hi : Function.Injective (zornCanonicalPencilImageColumns (F := F)) := by
      intro x y h
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
      · exact congrFun h 5
      · exact congrFun h 6
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Module.finrank_fintype_fun_eq_card]
  · rw [← hY, ← zornAutotopy_map_productsOnRight g, zornCanonicalPencil_productsOnRight,
      ← zornCanonicalPencilImage, hV]

end OctonionRank
