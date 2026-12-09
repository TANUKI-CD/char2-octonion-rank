import OctonionRank.LowerBound.ActualSchurCoefficients
import OctonionRank.LowerBound.RadicalExceptionalResidues
import OctonionRank.LowerBound.RadicalSchurApplication

namespace OctonionRank

open Polynomial Matrix Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [Infinite F]

set_option maxHeartbeats 800000 in
theorem zorn_reducible_radical_schur_polarization
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 12)
    (O : Matrix (Fin 8 ⊕ Fin 4) L F) (O' : Matrix L (Fin 8 ⊕ Fin 4) F)
    (I : Matrix L (Fin 8 ⊕ Fin 4) F) (I' : Matrix (Fin 8 ⊕ Fin 4) L F)
    (hO : O*O' = 1) (hO' : O'*O = 1) (hI : I*I' = 1) (hI' : I'*I = 1)
    (hOut : ∀ i j, O (Sum.inl i) j = zornTermOutputMatrix d L i j)
    (hIn : ∀ i j, I i (Sum.inl j) = zornTermInputMatrix d L i j)
    (p q z : Vec 8 F) (hp : p ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0)
    (hSepP : ∀ s : F, z ≠ s • p) (hSepQ : ∀ s : F, z ≠ s • q)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hOutside : ∀ i ∉ L, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNotAll : ∀ i ∈ L, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    (hPure : ∀ i ∈ L, dot (d.a i) z = 0 → dot (d.a i) p = 0 ∨ dot (d.a i) q = 0)
    [DecidableEq F] :
    let a : L → F := fun i => dot (d.a i.1) z
    let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
    let U (i : L) := Matrix.of (fun j k : Fin 4 => I' (Sum.inr j) i * O' i (Sum.inr k))
    let P₀ := O * diagonal a * I
    let R := -(P₀.toBlocks₂₁ * zornLeftCoordinateMatrix (zornConjugate z) * P₀.toBlocks₁₂)
    let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
    let k := (Finset.univ \ S).card
    finrank F R.mulVecLin.range ≤ 2 * finrank F K₀.mulVecLin.range ∧
      finrank F K₀.mulVecLin.range + 4 = finrank F R.mulVecLin.range + k := by
  classical
  dsimp only
  let a : L → F := fun i => dot (d.a i.1) z
  let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
  let U (i : L) := Matrix.of (fun j k : Fin 4 => I' (Sum.inr j) i * O' i (Sum.inr k))
  let P₀ := O * diagonal a * I
  let R := -(P₀.toBlocks₂₁ * zornLeftCoordinateMatrix (zornConjugate z) * P₀.toBlocks₁₂)
  let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
  let k := (Finset.univ \ S).card
  let K₂ (w : Vec 8 F) : Matrix (Fin 4) (Fin 4) F := ∑ i ∈ S, (dot (d.a i.1) w ^ 2 / a i ^ 3) • U i
  obtain ⟨T,hT⟩ := zorn_completed_radical_schur_coefficients d L O I z
  have hNorm (s t : F) : zornNorm (s • p+t • q) = s*t := by
    rw [zornNorm_add,zornNorm_smul,zornNorm_smul,hp0,hq0,mul_zero,mul_zero,
      zero_add,zero_add,zornPolar_smul_left,zornPolar_smul_right,hpq,mul_one]
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  have hLocal (s t : F) (i : Fin 18) (hi : i ∉ L) : dot (d.a i) (s • p+t • q) = 0 := by
    change dotLinear (d.a i) (s • p+t • q) = 0
    rw [map_add,map_smul,map_smul]
    change s * dot (d.a i) p + t * dot (d.a i) q = 0
    rw [(hOutside i hi).1,(hOutside i hi).2.1,mul_zero,mul_zero,add_zero]
  have hActiveReg : activeLabels d (p+q) ⊆ L := fun i hi => by
    by_contra hn
    exact (mem_activeLabels _ _ _).mp hi (by simpa using hLocal 1 1 i hn)
  have hExceptionalSet : Finset.univ \ S = Finset.univ.filter (fun i : L => a i = 0) := by
    ext i
    simp [S]
  have hDir (s t : F) (hw : zornNorm (s • p+t • q) ≠ 0) :
      R * K₂ (s • p+t • q) * R - T (s • p+t • q) * K₀ * T (s • p+t • q) =
        zornNorm (s • p+t • q) • R ∧
      finrank F K₀.mulVecLin.range + 4 = finrank F R.mulVecLin.range + k := by
    let w := s • p+t • q
    have hProd : s*t ≠ 0 := hNorm s t ▸ hw
    have hs : s ≠ 0 := left_ne_zero_of_mul hProd
    have ht : t ≠ 0 := right_ne_zero_of_mul hProd
    have hPolar : zornPolar z w = 0 := by
      change zornPolar z (s • p+t • q) = 0
      rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,zornPolar_symm z p,
        zornPolar_symm z q,hpz,hqz,mul_zero,mul_zero,add_zero]
    have hSlope (i : L) (hi : a i = 0) : dot (d.a i.1) w ≠ 0 := by
      have hEval : dot (d.a i.1) w = s*dot (d.a i.1) p + t*dot (d.a i.1) q := by
        change dotLinear (d.a i.1) (s • p+t • q) = _
        rw [map_add,map_smul,map_smul]
        rfl
      rw [hEval]
      rcases hPure i.1 i.2 hi with hp' | hq'
      · rw [hp',mul_zero,zero_add]
        apply mul_ne_zero ht
        rcases hNotAll i.1 i.2 with h | h | h
        · exact (h hp').elim
        · exact h
        · exact (h hi).elim
      · rw [hq',mul_zero,add_zero]
        apply mul_ne_zero hs
        rcases hNotAll i.1 i.2 with h | h | h
        · exact h
        · exact (h hq').elim
        · exact (h hi).elim
    have hPair (g : (conicTermInput d L).range.dualAnnihilator) (f : (conicTermOutput d L).ker) :
        ∑ i ∈ Finset.univ.filter (fun i : L => a i = 0),
          (dot (d.a i.1) w)⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0 := by
      rw [← hExceptionalSet]
      exact zorn_radical_exceptional_residue d L hL p q z (p+q) hp hq hSepP hSepQ hp0 hq0 hz0 hpz hqz
        hReg hActiveReg hOutside hNotAll hPure s t g f
    have hJ := zorn_completed_radical_pencil d L hL O O' I I' hO hO' hI hI' hOut hIn z w hz hz0 hw hPolar
      (fun i hi => (hOutside i hi).2.2) (hLocal s t) hSlope hPair
    obtain ⟨hR₀,hT₁⟩ := hT w
    dsimp only at hJ
    rw [hR₀,hT₁] at hJ
    exact ⟨hJ.1,hJ.2.2.2⟩
  obtain ⟨s,t,_,_,h₀,h₁,h₂,hP⟩ := zorn_reducible_frame_regular_direction_triple p q hp0 hq0 hpq
  let x := p+q
  let y := s • p+t • q
  have hx : x = (1 : F) • p+(1 : F) • q := by simp [x]
  have hxy : x+y = (1+s) • p+(1+t) • q := by
    dsimp only [x,y]
    rw [add_smul,add_smul,one_smul,one_smul]
    abel
  have hDx := hDir 1 1 (hx ▸ h₀)
  rw [← hx] at hDx
  have hDy := hDir s t h₁
  have hDxy := hDir (1+s) (1+t) (hxy ▸ h₂)
  rw [← hxy] at hDxy
  have hAdd : R * K₂ (x+y) * R = R * K₂ x * R + R * K₂ y * R := by
    have hSlopes (i : L) : dot (d.a i.1) (x+y) = dot (d.a i.1) x + dot (d.a i.1) y :=
      (dotLinear (d.a i.1)).map_add x y
    have hKAdd : K₂ (x+y) = K₂ x + K₂ y := by
      dsimp only [K₂]
      simp only [hSlopes]
      exact polynomial_comparison_second_coeff_additive S a _ _ U
    rw [hKAdd,Matrix.mul_add,Matrix.add_mul]
  have hP' : zornNorm (x+y) - zornNorm x - zornNorm y ≠ 0 := by
    have h : zornNorm (x+y) - zornNorm x - zornNorm y = zornPolar x y := by
      rw [zornNorm_add]
      abel
    exact h.symm ▸ hP
  exact ⟨polarized_matrix_sandwich_rank_bound K₀ R T (fun w => R*K₂ w*R) zornNorm x y
    hP' hAdd hDx.1 hDy.1 hDxy.1,hDx.2⟩

end OctonionRank
