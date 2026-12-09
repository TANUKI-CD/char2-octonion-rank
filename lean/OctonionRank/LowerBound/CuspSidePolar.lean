import OctonionRank.LowerBound.CuspSideIndep

/-! Independence of the polar sections of raw cuspidal side data.

If a nontrivial combination of the polar sections vanished, the covector
`φ = ∑ cᵢ² ξᵢ` would annihilate `a` and have zero polar pairing with `χ` at every label.
Every polar part `xₜ ∧ yₜ` is `a ∧ uₜ` (common factor), and pairing with `(φ, χ)` gives
`φ · uₜ = 0`.  So all polar parts lie in `a ∧ φ^⊥`, a space of dimension at most two,
contradicting the three-dimensional polar span of a common-factor side. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- `u ↦ a ∧ u` as a linear map. -/
def cuspSideWedgeLin (a : Vec 4 F) : Vec 4 F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun u := wedge a u
  map_add' u u' := by ext i j; simp only [wedge_apply, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' c u := by
    ext i j; simp only [wedge_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      RingHom.id_apply]; ring

theorem cuspSide_dotLinear_apply (φ u : Vec 4 F) : dotLinear φ u = dot φ u := rfl

theorem cuspSide_wedge_self [CharP F 2] (a : Vec 4 F) : wedge a a = 0 := by
  ext i j
  rw [wedge_apply, Matrix.zero_apply]
  linear_combination a i * a j * cuspSide_two (F := F)

/-- The bivectors `a ∧ u` with `φ · u = 0` span at most two dimensions. -/
theorem cuspSide_finrank_wedge_perp [CharP F 2] {a φ : Vec 4 F} (ha : a ≠ 0) (hφ : φ ≠ 0)
    (hφa : dot φ a = 0) :
    finrank F ((LinearMap.ker (dotLinear φ)).map (cuspSideWedgeLin a)) ≤ 2 := by
  set K := LinearMap.ker (dotLinear φ)
  have hK : finrank F K ≤ 3 := by
    have hlt : K ≠ ⊤ := by
      intro htop
      obtain ⟨i, hi⟩ := exists_ne_zero_coord hφ
      have hmem : (Pi.single i 1 : Vec 4 F) ∈ K := by rw [htop]; trivial
      apply hi
      have := LinearMap.mem_ker.mp hmem
      rwa [cuspSide_dotLinear_apply, dot_single_right] at this
    have := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  set f := (cuspSideWedgeLin a).domRestrict K
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at hrk
  have hker : 1 ≤ finrank F (LinearMap.ker f) := by
    by_contra h0
    have h0' : finrank F (LinearMap.ker f) = 0 := by omega
    have hbot := Submodule.finrank_eq_zero.mp h0'
    have haK : a ∈ K := LinearMap.mem_ker.mpr (by rw [cuspSide_dotLinear_apply]; exact hφa)
    have hmem : (⟨a, haK⟩ : K) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      ext i j
      simp [f, cuspSideWedgeLin, cuspSide_wedge_self]
    rw [hbot, Submodule.mem_bot] at hmem
    exact ha (congrArg Subtype.val hmem)
  omega

theorem cuspSide_dot_sub_smul (ψ χ z : Vec 4 F) (c : F) :
    dot (ψ - c • χ) z = dot ψ z - c * dot χ z := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {s : RegularSide F} {a : Vec 4 F}

namespace CuspSideData

/-- The polar sections are independent. -/
theorem l_indep (S : CuspSideData Q s.x s.y a) (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) (c : Fin 3 → F)
    (hc : ∑ i, C (c i) * cuspPoly Q.κ (S.d i) = 0) : c = 0 := by
  by_contra hne
  have h2 := cuspSide_two (F := F)
  set φ := ∑ i, c i ^ 2 • S.ξ i with hφdef
  have hφ0 : φ ≠ 0 := by
    intro h
    apply hne
    funext i
    have := Fintype.linearIndependent_iff.mp S.indep (fun i => c i ^ 2) h i
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hφa : dot φ a = 0 := by
    rw [cuspSide_dot_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [S.perp k, mul_zero]
  have hpol : ∀ t, dot φ (s.x t) * dot S.χ (s.y t) + dot S.χ (s.x t) * dot φ (s.y t) = 0 := by
    intro t
    have hE := congrArg (Polynomial.eval (Q.τ t)) hc
    rw [eval_sum_C_mul, Polynomial.eval_zero] at hE
    simp only [Fin.sum_univ_three] at hE
    rw [cuspSide_dot_sum, cuspSide_dot_sum]
    simp only [Fin.sum_univ_three]
    set l0 := (cuspPoly Q.κ (S.d 0)).eval (Q.τ t)
    set l1 := (cuspPoly Q.κ (S.d 1)).eval (Q.τ t)
    set l2 := (cuspPoly Q.κ (S.d 2)).eval (Q.τ t)
    linear_combination c 0 ^ 2 * S.polar t 0 + c 1 ^ 2 * S.polar t 1 + c 2 ^ 2 * S.polar t 2 +
      Q.lam t ^ 2 * (c 0 * l0 + c 1 * l1 + c 2 * l2) * hE -
      Q.lam t ^ 2 * (c 0 * l0 * (c 1 * l1) + c 0 * l0 * (c 2 * l2) + c 1 * l1 * (c 2 * l2)) * h2
  have hdot_aχ : dot a S.χ = 1 := by rw [dot_comm_vec]; exact S.unit
  have hle : s.polarSpan ≤ (LinearMap.ker (dotLinear φ)).map (cuspSideWedgeLin a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    have hM : RegularSide.polarPart (s.dyad t) = wedge (s.x t) (s.y t) := rfl
    have hSV : StarVanish a (wedge (s.x t) (s.y t)) := by
      intro ψ ψ' hψ hψ'
      rw [bil_wedge, dot_comm_vec (s.y t), dot_comm_vec (s.x t)]
      have hs := commonFactor_symm ha (hcf t) hψ hψ'
      linear_combination hs + dot ψ' (s.x t) * dot ψ (s.y t) * h2
    obtain ⟨u, hu⟩ := (starVanish_iff ha (wedge_isAlt _ _)).mp hSV
    have hφu : dot φ u = 0 := by
      have e1 := bil_wedge (s.x t) (s.y t) φ S.χ
      have e2 := bil_wedge a u φ S.χ
      rw [hu, e2, hφa, hdot_aχ, dot_comm_vec (s.y t), dot_comm_vec (s.x t)] at e1
      linear_combination e1 + hpol t
    refine ⟨u, LinearMap.mem_ker.mpr (by rw [cuspSide_dotLinear_apply]; exact hφu), ?_⟩
    change wedge a u = RegularSide.polarPart (s.dyad t)
    rw [hM, hu]
  have := Submodule.finrank_mono hle
  have h2' := cuspSide_finrank_wedge_perp ha hφ0 hφa
  omega

end CuspSideData

end OctonionRank
