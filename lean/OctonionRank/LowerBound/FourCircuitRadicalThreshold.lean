import OctonionRank.LowerBound.FourCircuitRadicalPencil
import OctonionRank.LowerBound.ReducibleRadicalThreshold

/-! Rank counts at a null radical input for an arbitrary number `8 + h` of local labels,
and the two consequences used for four-label circuits: a thirteen-label restriction admits
no null radical input with all labels active, nor one with a single inactive label carrying
a sparse opposing input. The twelve-label reducible threshold is restated without the
six-circuit hypothesis. -/

namespace OctonionRank

open Polynomial Matrix Module
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A value avoiding the root of a nonzero affine function. -/
theorem four_circuit_affine_ne_zero {γ δ t : F} (hγδ : γ ≠ 0 ∨ δ ≠ 0) (ht : t ≠ -γ/δ) :
    γ + t*δ ≠ 0 := by
  by_cases hδ : δ = 0
  · rw [hδ,mul_zero,add_zero]
    exact hγδ.resolve_right (not_not.mpr hδ)
  · intro he
    apply ht
    field_simp
    linear_combination he

/-- Two directions in a hyperbolic null pair with nonzero norms, nonzero norm of the sum, and
nonzero polar pairing, avoiding the kernels of finitely many functionals nonzero on the pair. -/
theorem four_circuit_direction_pair [CharP F 2] [Infinite F]
    (p q : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (T : Finset (Vec 8 F)) (hT : ∀ g ∈ T, dot g p ≠ 0 ∨ dot g q ≠ 0) :
    ∃ a₁ b₁ a₂ b₂ : F,
      zornNorm (a₁ • p + b₁ • q) ≠ 0 ∧ zornNorm (a₂ • p + b₂ • q) ≠ 0 ∧
      zornNorm ((a₁ • p + b₁ • q) + (a₂ • p + b₂ • q)) ≠ 0 ∧
      zornPolar (a₁ • p + b₁ • q) (a₂ • p + b₂ • q) ≠ 0 ∧
      ∀ g ∈ T, dot g (a₁ • p + b₁ • q) ≠ 0 ∧ dot g (a₂ • p + b₂ • q) ≠ 0 ∧
        dot g ((a₁ • p + b₁ • q) + (a₂ • p + b₂ • q)) ≠ 0 := by
  classical
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hNorm (x y : F) : zornNorm (x • p + y • q) = x*y := by
    rw [zornNorm_add,zornNorm_smul,zornNorm_smul,hp,hq,mul_zero,mul_zero,zero_add,zero_add,
      zornPolar_smul_left,zornPolar_smul_right,hpq,mul_one]
  have hDot (g : Vec 8 F) (x y : F) : dot g (x • p + y • q) = x * dot g p + y * dot g q := by
    change dotLinear g (x • p + y • q) = _
    rw [map_add,map_smul,map_smul]
    rfl
  have hSum (x y x' y' : F) : (x • p + y • q) + (x' • p + y' • q) = (x+x') • p + (y+y') • q := by
    rw [add_smul,add_smul]
    abel
  have hAlt (x : Vec 8 F) : zornPolar x x = 0 := by
    rw [zornPolar_self,hTwo,zero_mul]
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset F)
  have hc0 : c ≠ 0 := fun he => hc (by simp [he])
  have hc1 : 1 + c ≠ 0 := by
    intro he
    apply hc
    have e : c = 1 := by linear_combination he - hTwo
    simp [e]
  obtain ⟨l,hl⟩ := Infinite.exists_notMem_finset
    (insert 0 (T.image fun g => -dot g p / dot g q))
  have hl0 : l ≠ 0 := fun he => hl (by simp [he])
  have hlT (g : Vec 8 F) (hg : g ∈ T) : dot g p + l * dot g q ≠ 0 :=
    four_circuit_affine_ne_zero (hT g hg) (fun he => hl (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨g,hg,he.symm⟩)))
  obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset
    ({0,-l,-(l*c)} ∪ (T.image fun g => -(c * dot g p) / dot g q) ∪
      (T.image fun g => -((1+c) * dot g p + l * dot g q) / dot g q))
  have hm0 : m ≠ 0 := fun he => hm (by simp [he])
  have hml : l + m ≠ 0 := by
    intro he
    apply hm
    have e : m = -l := by linear_combination he
    simp [e]
  have hmlc : m + l*c ≠ 0 := by
    intro he
    apply hm
    have e : m = -(l*c) := by linear_combination he
    simp [e]
  have hmT₁ (g : Vec 8 F) (hg : g ∈ T) : c * dot g p + m * dot g q ≠ 0 := by
    refine four_circuit_affine_ne_zero ?_ (fun he => hm (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,hg,he.symm⟩))))
    rcases hT g hg with h | h
    · exact Or.inl (mul_ne_zero hc0 h)
    · exact Or.inr h
  have hmT₂ (g : Vec 8 F) (hg : g ∈ T) :
      ((1+c) * dot g p + l * dot g q) + m * dot g q ≠ 0 := by
    refine four_circuit_affine_ne_zero ?_ (fun he => hm (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨g,hg,he.symm⟩)))
    by_cases h : dot g q = 0
    · left
      rw [h,mul_zero,add_zero]
      exact mul_ne_zero hc1 ((hT g hg).resolve_right (not_not.mpr h))
    · exact Or.inr h
  refine ⟨1,l,c,m,?_,?_,?_,?_,fun g hg => ⟨?_,?_,?_⟩⟩
  · rw [hNorm,one_mul]
    exact hl0
  · rw [hNorm]
    exact mul_ne_zero hc0 hm0
  · rw [hSum,hNorm]
    exact mul_ne_zero hc1 hml
  · rw [zornPolar_add_left,zornPolar_add_right,zornPolar_add_right,
      zornPolar_smul_left,zornPolar_smul_left,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_smul_left,zornPolar_smul_left,zornPolar_smul_right,zornPolar_smul_right,
      hAlt p,hAlt q,hpq,zornPolar_symm q p,hpq]
    have e : 1 * (c * 0) + 1 * (m * 1) + (l * (c * 1) + l * (m * 0)) = m + l*c := by ring
    rw [e]
    exact hmlc
  · rw [hDot,one_mul]
    exact hlT g hg
  · rw [hDot]
    exact hmT₁ g hg
  · rw [hSum,hDot]
    have e : (1+c) * dot g p + (l+m) * dot g q = ((1+c) * dot g p + l * dot g q) + m * dot g q := by
      ring
    rw [e]
    exact hmT₂ g hg

omit [Field F] in
/-- Labels of a local set split into the inactive ones and the actual active set. -/
theorem four_circuit_local_inactive_card [Field F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (x : Vec 8 F) (hLocal : ∀ i ∉ L, dot (d.a i) x = 0) [DecidableEq F] :
    let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) x ≠ 0
    (Finset.univ \ S).card + (activeLabels d x).card = L.card := by
  classical
  dsimp only
  let S : Finset L := Finset.univ.filter fun i => dot (d.a i.1) x ≠ 0
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  have hS : S.map j = activeLabels d x := by
    ext i
    rw [mem_activeLabels]
    constructor
    · rintro hh
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hh
      exact (Finset.mem_filter.mp hu).2
    · intro hi
      have hiL : i ∈ L := by
        by_contra hn
        exact hi (hLocal i hn)
      exact Finset.mem_map.mpr ⟨⟨i,hiL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  rw [← hS,Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,
    Fintype.card_coe]
  have hSub := Finset.card_le_card (Finset.subset_univ S)
  rw [Finset.card_univ,Fintype.card_coe] at hSub
  omega

set_option maxHeartbeats 1000000 in
/-- Rank counts at a nonzero null input orthogonal to a hyperbolic null pair, for `8 + h`
local labels. Here `k` counts the local labels inactive at `x`, `u` and `ell` are the ranks of
the constant comparison and Schur matrices, and `dB`, `dC` are the opposing kernel dimensions
at `x`. Every inactive label must be nonzero on the pair, and the residues at inactive labels
must cancel for every direction in the pair. -/
theorem four_circuit_radical_rank_counts [CharP F 2] [Infinite F] (h : ℕ)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (hL : L.card = 8 + h)
    (x p q : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hxp : zornPolar x p = 0) (hxq : zornPolar x q = 0)
    (hOut : ∀ i ∉ L, dot (d.a i) x = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (hInactive : ∀ i ∈ L, dot (d.a i) x = 0 → dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0)
    [DecidableEq F]
    (hPair : ∀ a b : F, ∀ (g : (conicTermInput d L).range.dualAnnihilator)
      (f : (conicTermOutput d L).ker),
      ∑ i ∈ Finset.univ.filter (fun i : L => dot (d.a i.1) x = 0),
        (dot (d.a i.1) (a • p + b • q))⁻¹ * f.1 i * g.1 (Pi.single i 1) = 0) :
    ∃ k u ell : ℕ, k + (activeLabels d x).card = 8 + h ∧ u + 8 = ell + k + h ∧ ell ≤ 2*u ∧
      ell + finrank F (labelKernel d.b (activeLabels d x)) ≤ 4 ∧
      ell + finrank F (labelKernel d.c (activeLabels d x)) ≤ 4 := by
  classical
  let T : Finset (Vec 8 F) := (L.filter fun i => dot (d.a i) x = 0).image d.a
  have hT : ∀ g ∈ T, dot g p ≠ 0 ∨ dot g q ≠ 0 := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hiL,hix⟩ := Finset.mem_filter.mp hi
    exact hInactive i hiL hix
  obtain ⟨a₁,b₁,a₂,b₂,hN₁,hN₂,hN₁₂,hP₁₂,hG⟩ := four_circuit_direction_pair p q hp0 hq0 hpq T hT
  let w₁ := a₁ • p + b₁ • q
  let w₂ := a₂ • p + b₂ • q
  have hLin (i : Fin 18) (a b : F) : dot (d.a i) (a • p + b • q) = a * dot (d.a i) p + b * dot (d.a i) q := by
    change dotLinear (d.a i) (a • p + b • q) = _
    rw [map_add,map_smul,map_smul]
    rfl
  have hLocalPQ (a b : F) (i : Fin 18) (hi : i ∉ L) : dot (d.a i) (a • p + b • q) = 0 := by
    rw [hLin,(hOut i hi).2.1,(hOut i hi).2.2,mul_zero,mul_zero,add_zero]
  have hPolarPQ (a b : F) : zornPolar x (a • p + b • q) = 0 := by
    rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,hxp,hxq,mul_zero,mul_zero,
      add_zero]
  have hw₁₂ : w₁ + w₂ = (a₁+a₂) • p + (b₁+b₂) • q := by
    dsimp only [w₁,w₂]
    rw [add_smul,add_smul]
    abel
  have hLocalX (i : Fin 18) (hi : i ∉ L) : dot (d.a i) x = 0 := (hOut i hi).1
  obtain ⟨O,O',I,I',hO,hO',hI,hI',hOutM,hInM⟩ :=
    four_circuit_local_slice_frames h d L hL w₁ hN₁ (hLocalPQ a₁ b₁)
  obtain ⟨Tm,hTm⟩ := four_circuit_completed_radical_schur_coefficients d L O I x
  let a : L → F := fun i => dot (d.a i.1) x
  let S : Finset L := Finset.univ.filter fun i => a i ≠ 0
  let U (i : L) := Matrix.of (fun j k : Fin h => I' (Sum.inr j) i * O' i (Sum.inr k))
  let P₀ := O * diagonal a * I
  let R := -(P₀.toBlocks₂₁ * zornLeftCoordinateMatrix (zornConjugate x) * P₀.toBlocks₁₂)
  let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
  let k := (Finset.univ \ S).card
  let K₂ (w : Vec 8 F) : Matrix (Fin h) (Fin h) F := ∑ i ∈ S, (dot (d.a i.1) w ^ 2 / a i ^ 3) • U i
  have hDir (a' b' : F) (hw : zornNorm (a' • p + b' • q) ≠ 0)
      (hSl : ∀ i : L, dot (d.a i.1) x = 0 → dot (d.a i.1) (a' • p + b' • q) ≠ 0) :
      R * K₂ (a' • p + b' • q) * R - Tm (a' • p + b' • q) * K₀ * Tm (a' • p + b' • q) =
        zornNorm (a' • p + b' • q) • R ∧
      finrank F K₀.mulVecLin.range + 8 = finrank F R.mulVecLin.range + k + h := by
    have hJ := four_circuit_completed_radical_pencil h d L hL O O' I I' hO hO' hI hI' hOutM hInM
      x (a' • p + b' • q) hx hx0 hw (hPolarPQ a' b') hLocalX (hLocalPQ a' b') hSl (hPair a' b')
    obtain ⟨hR₀,hT₁⟩ := hTm (a' • p + b' • q)
    dsimp only at hJ
    rw [hR₀,hT₁] at hJ
    exact hJ
  have hSlope (a' b' : F) (hg : ∀ g ∈ T, dot g (a' • p + b' • q) ≠ 0) (i : L)
      (hi : dot (d.a i.1) x = 0) : dot (d.a i.1) (a' • p + b' • q) ≠ 0 :=
    hg (d.a i.1) (Finset.mem_image.mpr ⟨i.1,Finset.mem_filter.mpr ⟨i.2,hi⟩,rfl⟩)
  have hD₁ := hDir a₁ b₁ hN₁ (hSlope a₁ b₁ fun g hg => (hG g hg).1)
  have hD₂ := hDir a₂ b₂ hN₂ (hSlope a₂ b₂ fun g hg => (hG g hg).2.1)
  have hN₁₂' : zornNorm ((a₁+a₂) • p + (b₁+b₂) • q) ≠ 0 := hw₁₂ ▸ hN₁₂
  have hD₁₂ := hDir (a₁+a₂) (b₁+b₂) hN₁₂' (hSlope (a₁+a₂) (b₁+b₂) fun g hg => hw₁₂ ▸ (hG g hg).2.2)
  rw [← hw₁₂] at hD₁₂
  have hAdd : R * K₂ (w₁+w₂) * R = R * K₂ w₁ * R + R * K₂ w₂ * R := by
    have hSlopes (i : L) : dot (d.a i.1) (w₁+w₂) = dot (d.a i.1) w₁ + dot (d.a i.1) w₂ :=
      (dotLinear (d.a i.1)).map_add w₁ w₂
    have hKAdd : K₂ (w₁+w₂) = K₂ w₁ + K₂ w₂ := by
      dsimp only [K₂]
      simp only [hSlopes]
      exact polynomial_comparison_second_coeff_additive S a _ _ U
    rw [hKAdd,Matrix.mul_add,Matrix.add_mul]
  have hP' : zornNorm (w₁+w₂) - zornNorm w₁ - zornNorm w₂ ≠ 0 := by
    have e : zornNorm (w₁+w₂) - zornNorm w₁ - zornNorm w₂ = zornPolar w₁ w₂ := by
      rw [zornNorm_add]
      abel
    exact e.symm ▸ hP₁₂
  have hPolar := polarized_matrix_sandwich_rank_bound K₀ R Tm (fun w => R*K₂ w*R) zornNorm w₁ w₂
    hP' hAdd hD₁.1 hD₂.1 hD₁₂.1
  obtain ⟨hLeft,hRight⟩ := four_circuit_radical_opposing_rank_bounds d L O I hOutM hInM x hx hx0 hLocalX
  have hK := four_circuit_local_inactive_card d L x hLocalX
  dsimp only at hK
  refine ⟨k,finrank F K₀.mulVecLin.range,finrank F R.mulVecLin.range,?_,hD₁.2,hPolar,hLeft,hRight⟩
  rw [← hL]
  exact hK

end OctonionRank
