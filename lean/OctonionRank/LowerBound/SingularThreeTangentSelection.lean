import OctonionRank.LowerBound.TangentMixedPair
import OctonionRank.LowerBound.FiveCircuitGroups

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2]

/-- From a totally singular three-space of normals choose two actual labels
whose addition leaves a three-dimensional annihilator with a null radical
and two mutually paired tangent directions. -/
theorem tangent_selection_from_singular_three
    (a : Fin 18 → Vec 8 F) (hSep : ∀ x, x ≠ 0 → ∃ i, dot (a i) x ≠ 0)
    (D : Submodule F (Vec 8 F)) (hD : finrank F D = 3) (hSing : TotallySingular D) :
    ∃ i j : Fin 18, i ≠ j ∧
      (∃ u ∈ D, dot (a i) u ≠ 0) ∧ (∃ v ∈ D, dot (a j) v ≠ 0) ∧
      ∃ x ∈ D, ∃ y z : Vec 8 F,
        x ≠ 0 ∧ (∀ v ∈ D, zornPolar v y = 0 ∧ zornPolar v z = 0) ∧
        (dot (a i) x = 0 ∧ dot (a j) x = 0) ∧
        (dot (a i) y = 0 ∧ dot (a j) y = 0) ∧
        (dot (a i) z = 0 ∧ dot (a j) z = 0) ∧ zornPolar y z = 1 := by
  have hDD (u v : Vec 8 F) (hu : u ∈ D) (hv : v ∈ D) : zornPolar u v = 0 := by
    rw [← zornNorm_polar, hSing _ hu, hSing _ hv, hSing _ (D.add_mem hu hv)]
    ring
  have hDb : D ≠ ⊥ := by intro h; rw [h, finrank_bot] at hD; omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDb
  obtain ⟨i, hi⟩ := hSep u hu0
  let D₁ := D ⊓ (dotLinear (a i)).ker
  have hD₁' := finrank_inf_dot_ker D (a i) ⟨u, hu, hi⟩
  have hD₁ : finrank F D₁ = 2 := by
    change finrank F D₁ + 1 = finrank F D at hD₁'
    omega
  have hD₁b : D₁ ≠ ⊥ := by intro h; rw [h, finrank_bot] at hD₁; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD₁b
  obtain ⟨j, hj⟩ := hSep v hv0
  have hvi : dot (a i) v = 0 := hv.2
  have hij : i ≠ j := fun h => hj (h ▸ hvi)
  let K := D₁ ⊓ (dotLinear (a j)).ker
  have hK' := finrank_inf_dot_ker D₁ (a j) ⟨v, hv, hj⟩
  have hK : finrank F K = 1 := by
    change finrank F K + 1 = finrank F D₁ at hK'
    omega
  have hKb : K ≠ ⊥ := by intro h; rw [h, finrank_bot] at hK; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKb
  let p := polarDualCoordinates (a i)
  let q := polarDualCoordinates (a j)
  let u' := (dot (a i) u)⁻¹ • u
  let v' := (dot (a j) v)⁻¹ • v
  have hu'D : u' ∈ D := D.smul_mem _ hu
  have hv'D : v' ∈ D := D.smul_mem _ hv.1
  have hpu : zornPolar p u' = 1 := by
    rw [show u' = (dot (a i) u)⁻¹ • u from rfl, zornPolar_smul_right,
      ← dot_polarDualCoordinates, inv_mul_cancel₀ hi]
  have hup : zornPolar u' p = 1 := by rwa [zornPolar_symm]
  have hpv : zornPolar p v' = 0 := by
    rw [show v' = (dot (a j) v)⁻¹ • v from rfl, zornPolar_smul_right,
      ← dot_polarDualCoordinates, hvi, mul_zero]
  have hqv : zornPolar q v' = 1 := by
    rw [show v' = (dot (a j) v)⁻¹ • v from rfl, zornPolar_smul_right,
      ← dot_polarDualCoordinates, inv_mul_cancel₀ hj]
  let H₆ := pairOrthogonal ⊤ u' p
  obtain ⟨hH₆, hReg₆⟩ := zorn_pair_orthogonal_top_regular u' p hup
  have hv'6 : v' ∈ H₆ := (mem_pairOrthogonal _ _ _ _).mpr
    ⟨Submodule.mem_top, hDD _ _ hu'D hv'D, hpv⟩
  let q' := pairOrthogonalProjection u' p q
  have hq'6 : q' ∈ H₆ := pairOrthogonalProjection_mem Submodule.mem_top
    Submodule.mem_top Submodule.mem_top (zornPolar_alternating u')
    (zornPolar_alternating p) hup
  have hvq' : zornPolar v' q' = 1 := by
    rw [zornPolar_symm, pairOrthogonalProjection_polar hv'6]
    exact hqv
  let H₄ := pairOrthogonal H₆ v' q'
  have hReg₄ : ZornPolarRegular H₄ := pairOrthogonal_regular_of_self
    hReg₆ hv'6 hq'6 (zornPolar_alternating v') (zornPolar_alternating q') hvq'
  have hH₄' := pairOrthogonal_finrank_of_self H₆ hv'6 hq'6
    (zornPolar_alternating v') (zornPolar_alternating q') hvq'
  have hH₄ : finrank F H₄ = 4 := by
    change finrank F H₄ + 2 = finrank F H₆ at hH₄'
    change finrank F H₆ = 6 at hH₆
    omega
  have hxD : x ∈ D := hx.1.1
  have hxi : dot (a i) x = 0 := hx.1.2
  have hxj : dot (a j) x = 0 := hx.2
  have hx₆ : x ∈ H₆ := (mem_pairOrthogonal _ _ _ _).mpr
    ⟨Submodule.mem_top, hDD _ _ hu'D hxD, by rwa [← dot_polarDualCoordinates]⟩
  have hx₄ : x ∈ H₄ := (mem_pairOrthogonal _ _ _ _).mpr
    ⟨hx₆, hDD _ _ hv'D hxD, by rwa [pairOrthogonalProjection_polar hx₆,
      ← dot_polarDualCoordinates]⟩
  obtain ⟨m, hm, y, hy, z, hz, hxm, hxy, hxz, hyz⟩ :=
    tangent_directions_of_regular_four hH₄ hReg₄ hx₄ hx0
  have htests (b : Vec 8 F) (hb : b ∈ H₄) (hxb : zornPolar x b = 0) :
      (∀ a ∈ D, zornPolar a b = 0) ∧ dot (a i) b = 0 ∧ dot (a j) b = 0 := by
    obtain ⟨hb₆, hvb, hqb⟩ := (mem_pairOrthogonal _ _ _ _).mp hb
    obtain ⟨_, hub, hpb⟩ := (mem_pairOrthogonal _ _ _ _).mp hb₆
    refine ⟨?_, by rwa [dot_polarDualCoordinates], ?_⟩
    · intro d hd
      let b₁ := d - (zornPolar p d) • u'
      have hb₁ : b₁ ∈ D₁ := by
        refine ⟨D.sub_mem hd (D.smul_mem _ hu'D), ?_⟩
        change dot (a i) b₁ = 0
        rw [dot_polarDualCoordinates]
        change zornPolar p (d - (zornPolar p d) • u') = 0
        rw [zornPolar_sub_right, zornPolar_smul_right, hpu, mul_one, sub_self]
      let b₂ := b₁ - (zornPolar q b₁) • v'
      have hv₁ : v' ∈ D₁ := by
        refine ⟨hv'D, ?_⟩
        change dot (a i) v' = 0
        rwa [dot_polarDualCoordinates]
      have hb₂ : b₂ ∈ K := by
        refine ⟨D₁.sub_mem hb₁ (D₁.smul_mem _ hv₁), ?_⟩
        change dot (a j) b₂ = 0
        rw [dot_polarDualCoordinates]
        change zornPolar q (b₁ - (zornPolar q b₁) • v') = 0
        rw [zornPolar_sub_right, zornPolar_smul_right, hqv, mul_one, sub_self]
      obtain ⟨s, hs⟩ := proportional_of_finrank_one hK hx hx0 hb₂
      have hzero : zornPolar b₂ b = 0 := by rw [hs, zornPolar_smul_left, hxb, mul_zero]
      change zornPolar (b₁ - zornPolar q b₁ • v') b = 0 at hzero
      rw [zornPolar_sub_left, zornPolar_smul_left, hvb, mul_zero, sub_zero] at hzero
      change zornPolar (d - zornPolar p d • u') b = 0 at hzero
      rwa [zornPolar_sub_left, zornPolar_smul_left, hub, mul_zero, sub_zero] at hzero
    · rw [dot_polarDualCoordinates, ← pairOrthogonalProjection_polar hb₆]
      exact hqb
  obtain ⟨hDy, hyi, hyj⟩ := htests y hy hxy
  obtain ⟨hDz, hzi, hzj⟩ := htests z hz hxz
  exact ⟨i, j, hij, ⟨u, hu, hi⟩, ⟨v, hv.1, hj⟩, x, hxD, y, z, hx0,
    fun b hb => ⟨hDy b hb, hDz b hb⟩, ⟨hxi, hxj⟩, ⟨hyi, hyj⟩, ⟨hzi, hzj⟩, hyz⟩

end SixWiseFlat
end OctonionRank
