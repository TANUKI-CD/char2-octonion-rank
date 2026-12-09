import OctonionRank.LowerBound.ZornTangentLifts

namespace OctonionRank

open Module

variable {R : Type*} [CommRing R]

def tangentPairRows (b₁ b₂ : Vec 8 R) : Vec 8 R →ₗ[R] Vec 2 R :=
  LinearMap.pi ![dotLinear b₁, dotLinear b₂]

def tangentPairColumns (c₁ c₂ : Vec 8 R) : Vec 2 R →ₗ[R] Vec 8 R :=
  (LinearMap.smulRight (LinearMap.proj 0) c₁) + (LinearMap.smulRight (LinearMap.proj 1) c₂)

theorem tangentPairColumns_range (c₁ c₂ : Vec 8 R) :
    (tangentPairColumns c₁ c₂).range = Submodule.span R {c₁, c₂} := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change v 0 • c₁ + v 1 • c₂ ∈ Submodule.span R {c₁, c₂}
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h | hv
    · rw [h]
      exact ⟨![1, 0], by change (1 : R) • c₁ + (0 : R) • c₂ = c₁; simp⟩
    · rw [Set.mem_singleton_iff.mp hv]
      exact ⟨![0, 1], by change (0 : R) • c₁ + (1 : R) • c₂ = c₂; simp⟩

variable [CharP R 2]

/-- At a null anchor with twelve active labels, commuting tangent lifts
covers the tested kernel by the two conjugate correction outputs. -/
theorem zorn_two_correction_cover {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 R) r)
    (I : Finset (Fin r)) (i j : Fin r) (w : I → Rˣ) {p y z : Vec 8 R}
    (hw : ∀ k : I, (w k : R) = dot (d.a k) p)
    (hp : ∀ k ∉ I, dot (d.a k) p = 0)
    (hyz0 : ∀ k ∉ I, k ≠ i → k ≠ j → dot (d.a k) y = 0 ∧ dot (d.a k) z = 0)
    (hRange : (zornLeft (zornConjugate p)).ker ≤ (zornLeft p).range)
    (hFill : (tangentLabelOutput d I).ker ≤ (zornLeft p).ker.map (tangentLabelInput d p I))
    (hpy : zornPolar p y = 0) (hpz : zornPolar p z = 0) (hyz : zornPolar y z = 1)
    {v : Vec 8 R} (hv : zorn p v = 0) (hvi : dot (d.b i) v = 0) (hvj : dot (d.b j) v = 0) :
    v ∈ (tangentPairColumns (zorn (zornConjugate p) (d.c i))
      (zorn (zornConjugate p) (d.c j))).range := by
  classical
  let B := tangentLabelInput d p I
  let C := tangentLabelOutput d I
  let X := tangentLabelLift d I w y
  let Y := tangentLabelLift d I w z
  let G := Submodule.span R {d.c i, d.c j}
  have herror (x : Vec 8 R) (hx : ∀ k ∉ I, k ≠ i → k ≠ j → dot (d.a k) x = 0)
      (u : Vec 8 R) :
      zorn x u - C (tangentLabelLift d I w x (B u)) ∈ G := by
    rw [show C = tangentLabelOutput d I from rfl, show B = tangentLabelInput d p I from rfl,
      tangentLabel_error d I w hw]
    apply Submodule.sum_mem
    intro k hk
    by_cases hki : k = i
    · exact G.smul_mem _ (Submodule.subset_span (by simp [hki]))
    by_cases hkj : k = j
    · exact G.smul_mem _ (Submodule.subset_span (by simp [hkj]))
    · rw [hx k (Finset.mem_compl.mp hk) hki hkj, zero_mul, zero_smul]
      exact G.zero_mem
  have htest (x : Vec 8 R) (hx : ∀ k ∉ I, k ≠ i → k ≠ j → dot (d.a k) x = 0) :
      C (tangentLabelLift d I w x (B v)) = zorn x v := by
    symm
    apply sub_eq_zero.mp
    rw [show C = tangentLabelOutput d I from rfl, show B = tangentLabelInput d p I from rfl,
      tangentLabel_error d I w hw]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hki : k = i
    · simp [hki, hvi]
    by_cases hkj : k = j
    · simp [hkj, hvj]
    · simp [hx k (Finset.mem_compl.mp hk) hki hkj]
  have hy0 (k : Fin r) (hk : k ∉ I) (hi : k ≠ i) (hj : k ≠ j) :
      dot (d.a k) y = 0 := (hyz0 k hk hi hj).1
  have hz0 (k : Fin r) (hk : k ∉ I) (hi : k ≠ i) (hj : k ≠ j) :
      dot (d.a k) z = 0 := (hyz0 k hk hi hj).2
  have h := zorn_tangent_kernel_le_corrections B C X Y G hRange hFill hpy hpz hyz
    (tangentLabelLift_commute d I w y z) (tangentLabel_anchor d I hp)
    (herror y hy0) (herror z hz0) hv (htest y hy0) (htest z hz0)
  rw [tangentPairColumns_range]
  rwa [show G = Submodule.span R {d.c i, d.c j} from rfl,
    Submodule.map_span, Set.image_pair] at h

section Field

variable {F : Type*} [Field F]

/-- The inclusion into a two-column span is equality in a four-space, since
two rows can remove at most two of its dimensions. -/
theorem two_corrections_eq_kernel
    (A : Vec 2 F →ₗ[F] Vec 8 F) (B : Vec 8 F →ₗ[F] Vec 2 F)
    (Q : Vec 8 F →ₗ[F] Vec 8 F) (hQ : finrank F Q.range = 4)
    (hCover : ∀ v ∈ Q.range, B v = 0 → v ∈ A.range) :
    Function.Injective A ∧ Function.Surjective (B.comp Q) ∧ ∀ t, B (A t) = 0 := by
  let b := B.domRestrict Q.range
  have hK : b.ker.map Q.range.subtype ≤ A.range := by
    rintro _ ⟨v, hv, rfl⟩
    exact hCover v v.2 (LinearMap.mem_ker.mp hv)
  have hAk := Submodule.finrank_mono hK
  rw [Submodule.finrank_map_subtype_eq] at hAk
  have hdim : finrank F (Vec 2 F) = 2 := by simp [Module.finrank_fintype_fun_eq_card]
  have hAk' := A.finrank_range_add_finrank_ker
  rw [hdim] at hAk'
  have hbk := b.finrank_range_add_finrank_ker
  change _ = finrank F Q.range at hbk
  rw [hQ] at hbk
  have hbr := Submodule.finrank_le b.range
  rw [hdim] at hbr
  have hAe : finrank F A.range = 2 := by omega
  have hbe : finrank F b.range = 2 := by omega
  have hKe : finrank F b.ker = 2 := by omega
  have h_eq : b.ker.map Q.range.subtype = A.range := by
    apply Submodule.eq_of_le_of_finrank_eq hK
    rw [Submodule.finrank_map_subtype_eq, hKe, hAe]
  have hbs := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (hbe.trans hdim.symm) : b.range = ⊤)
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)), ?_, ?_⟩
  · intro y
    obtain ⟨v, hv⟩ := hbs y
    obtain ⟨x, hx⟩ := v.2
    exact ⟨x, by change B (Q x) = y; rw [hx]; exact hv⟩
  · intro t
    have ht : A t ∈ A.range := ⟨t, rfl⟩
    rw [← h_eq] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    rw [← hv']
    exact LinearMap.mem_ker.mp hv

end Field
end OctonionRank
