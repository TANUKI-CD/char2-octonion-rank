import OctonionRank.LowerBound.RegularTenFlatPolarSquareMain
import Mathlib.Tactic.Module
import Mathlib.Tactic.ComputeDegree

/-! Assembly of the complementary case with a square label. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- First chart equation. -/
def chartPhi₁ (r02 r12 μ : F) (v : Vec 4 F) : F := v 2 - μ ^ 2 * (r12 ^ 2 * v 0 + r02 ^ 2 * v 1)

/-- Second chart equation. -/
def chartPhi₂ (r03 r13 μ : F) (v : Vec 4 F) : F := v 3 - μ ^ 2 * (r13 ^ 2 * v 0 + r03 ^ 2 * v 1)

theorem chartPhi₁_add (r02 r12 μ : F) (v w : Vec 4 F) :
    chartPhi₁ r02 r12 μ (v + w) = chartPhi₁ r02 r12 μ v + chartPhi₁ r02 r12 μ w := by
  simp [chartPhi₁]; ring

theorem chartPhi₁_smul (r02 r12 μ c : F) (v : Vec 4 F) :
    chartPhi₁ r02 r12 μ (c • v) = c * chartPhi₁ r02 r12 μ v := by
  simp [chartPhi₁]; ring

theorem chartPhi₂_add (r03 r13 μ : F) (v w : Vec 4 F) :
    chartPhi₂ r03 r13 μ (v + w) = chartPhi₂ r03 r13 μ v + chartPhi₂ r03 r13 μ w := by
  simp [chartPhi₂]; ring

theorem chartPhi₂_smul (r03 r13 μ c : F) (v : Vec 4 F) :
    chartPhi₂ r03 r13 μ (c • v) = c * chartPhi₂ r03 r13 μ v := by
  simp [chartPhi₂]; ring

/-- The two chart equations applied to a diagonal of a chart dyad. -/
theorem chartPhi_diag (r02 r03 r12 r13 μ ε a b : F) :
    chartPhi₁ r02 r12 μ (ε • vmul (chartP₁ r12 r13 μ) (chartP₂ r02 r03 μ) +
        a • vsq (chartP₁ r12 r13 μ) + b • vsq (chartP₂ r02 r03 μ)) = ε * (μ ^ 2 * r12 * r02) ∧
      chartPhi₂ r03 r13 μ (ε • vmul (chartP₁ r12 r13 μ) (chartP₂ r02 r03 μ) +
        a • vsq (chartP₁ r12 r13 μ) + b • vsq (chartP₂ r02 r03 μ)) = ε * (μ ^ 2 * r13 * r03) := by
  constructor <;> simp [chartPhi₁, chartPhi₂, vmul, vsq, chartP₁, chartP₂] <;> ring

/-- With nondegenerate mixed block, a vector with zero first two coordinates lies in the
plane at infinity of the chart. -/
theorem mem_chart_infinity {r02 r03 r12 r13 : F} (hδ : r12 * r03 - r02 * r13 ≠ 0) {ρ : Vec 4 F}
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 0) :
    ρ ∈ Submodule.span F {![0, 0, 1 * r12, 1 * r13], ![0, 0, 1 * r02, 1 * r03]} := by
  obtain ⟨Di, hDi⟩ : ∃ Di : F, (r12 * r03 - r02 * r13) * Di = 1 :=
    ⟨(r12 * r03 - r02 * r13)⁻¹, mul_inv_cancel₀ hδ⟩
  refine Submodule.mem_span_pair.mpr ⟨(r03 * ρ 2 - r02 * ρ 3) * Di, (r12 * ρ 3 - r13 * ρ 2) * Di, ?_⟩
  funext i
  fin_cases i
  · simp [h0]
  · simp [h1]
  · simp; linear_combination ρ 2 * hDi
  · simp; linear_combination ρ 3 * hDi

namespace RegularSide

variable (s : RegularSide F)

theorem complementary_three_false [CharP F 2] [IsAlgClosed F] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (a b : Fin 10) (hxa : s.x a = Pi.single 0 1) (hya : s.y a = Pi.single 1 1)
    (hxb : s.x b = Pi.single 2 1) (hyb : s.y b = Pi.single 3 1)
    (h3 : finrank F s.polarSpan = 3) : False := by
  classical
  have hc2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨-, r02, r03, r12, r13, hδ, hfac⟩ :=
    s.complementary_canonical_structure h3.le a b hxa hya hxb hyb
  set δ := r02 * r13 + r03 * r12 with hδdef
  have hδ' : r12 * r03 - r02 * r13 ≠ 0 := by
    intro h; apply hδ; linear_combination h + (r02 * r13) * hc2
  let f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F :=
    { toFun := fun M => r13 * M 2 0 + r03 * M 2 1 - r12 * M 0 3 - r02 * M 1 3
      map_add' := fun M N => by simp only [Matrix.add_apply]; ring
      map_smul' := fun c M => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Am : Matrix (Fin 4) (Fin 4) F := !![0, 0, 0, r03; 0, 0, 0, r13; 0, 0, 0, 0; r03, r13, 0, 0]
  have hAm : IsAltMatrix Am := ⟨fun i => by fin_cases i <;> rfl,
    fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩
  have hfA : f Am ≠ 0 := by
    change r13 * Am 2 0 + r03 * Am 2 1 - r12 * Am 0 3 - r02 * Am 1 3 ≠ 0
    simp [Am]
    intro h
    apply hδ
    linear_combination -h - (r12 * r03 + r02 * r13) * hc2 + (r02 * r13 + r03 * r12) * hc2
  obtain ⟨t₀, ht₀⟩ := s.exists_functional_dyad_ne_zero f hAm hfA
  have hfkill : ∀ u, PairIndependent (s.x u) (s.y u) → f (s.dyad u) = 0 := by
    intro u hu
    obtain ⟨l, m, -, h1, h2⟩ := hfac u hu
    exact equal_blocks_dyad_zero r02 r03 r12 r13 l m h1 h2
  have ht0n : ¬ PairIndependent (s.x t₀) (s.y t₀) := fun h => ht₀ (hfkill t₀ h)
  have hsq : polarPart (s.dyad t₀) = 0 := (not_pairIndependent_iff_polarPart (hx t₀)).mp ht0n
  have hns : ∀ u, u ≠ t₀ → PairIndependent (s.x u) (s.y u) := by
    intro u hu
    by_contra h
    exact hu (s.square_unique_of_three hind hx hy h3
      ((not_pairIndependent_iff_polarPart (hx u)).mp h) hsq)
  obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx t₀) hsq
  have hc0 : c ≠ 0 := by rintro rfl; exact hy t₀ (by rw [hc, zero_smul])
  have hρ : ∀ μ, s.x t₀ ∉ Submodule.span F {chartP₁ r12 r13 μ, chartP₂ r02 r03 μ} := by
    intro μ hm
    apply ht₀
    have hm' : s.y t₀ ∈ Submodule.span F {chartP₁ r12 r13 μ, chartP₂ r02 r03 μ} := by
      rw [hc]; exact Submodule.smul_mem _ c hm
    exact equal_blocks_dyad_zero r02 r03 r12 r13 1 μ hm hm'
  have hρ0 : ¬ (s.x t₀ 0 = 0 ∧ s.x t₀ 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply ht₀
    have hm := mem_chart_infinity hδ' h0 h1
    have hm' : s.y t₀ ∈ Submodule.span F {![0, 0, 1 * r12, 1 * r13], ![0, 0, 1 * r02, 1 * r03]} := by
      rw [hc]; exact Submodule.smul_mem _ c hm
    exact equal_blocks_dyad_zero r02 r03 r12 r13 0 1 (by simpa using hm) (by simpa using hm')
  have hpa : PairIndependent (s.x a) (s.y a) := by
    rw [hxa, hya]; exact ⟨0, 1, by simp⟩
  have hpb : PairIndependent (s.x b) (s.y b) := by
    rw [hxb, hyb]; exact ⟨2, 3, by simp⟩
  have hat : a ≠ t₀ := by rintro rfl; exact ht0n hpa
  have hbt : b ≠ t₀ := by rintro rfl; exact ht0n hpb
  have hab : a ≠ b := by
    rintro rfl
    have := congrFun (hxa.symm.trans hxb) 0
    simp at this
  -- chart data for the labels other than b and t₀
  let ι := {u : Fin 10 // u ≠ b ∧ u ≠ t₀}
  have hcard : Fintype.card ι = 8 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun u : Fin 10 => u ≠ b ∧ u ≠ t₀) = (Finset.univ.erase b).erase t₀ := by
      ext u; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hbt]), Finset.card_erase_of_mem (by simp)]
    simp
  have hdata : ∀ u : ι, ∃ μ p1 p2 q1 q2 : F,
      s.x u.1 = p1 • chartP₁ r12 r13 μ + p2 • chartP₂ r02 r03 μ ∧
      s.y u.1 = q1 • chartP₁ r12 r13 μ + q2 • chartP₂ r02 r03 μ := by
    intro u
    obtain ⟨μ, hxu, hyu⟩ := s.complementary_chart hind hx hy h3 hxb hyb hsq hfac
      (hns u.1 u.2.2) u.2.1 u.2.2
    obtain ⟨p1, p2, hp⟩ := Submodule.mem_span_pair.mp hxu
    obtain ⟨q1, q2, hq⟩ := Submodule.mem_span_pair.mp hyu
    exact ⟨μ, p1, p2, q1, q2, hp.symm, hq.symm⟩
  choose μ p1 p2 q1 q2 hxu hyu using hdata
  let ε : ι → F := fun u => p1 u * q2 u + p2 u * q1 u
  let Pc : F → Matrix (Fin 4) (Fin 4) F := fun m =>
    polarPart (dyadMatrix (chartP₁ r12 r13 m) (chartP₂ r02 r03 m))
  have hω (u : ι) : polarPart (s.dyad u.1) = ε u • Pc (μ u) := by
    rw [dyad_eq, hxu, hyu, polarPart_combination]
  have hε (u : ι) : ε u ≠ 0 := by
    intro h0
    apply polarPart_ne_zero_of_pairIndependent (hns u.1 u.2.2)
    change polarPart (s.dyad u.1) = 0
    rw [hω, h0, zero_smul]
  have hdiag (u : ι) : (fun i => s.x u.1 i * s.y u.1 i) = ε u • vmul (chartP₁ r12 r13 (μ u))
      (chartP₂ r02 r03 (μ u)) + (p1 u * q1 u) • vsq (chartP₁ r12 r13 (μ u)) +
      (p2 u * q2 u) • vsq (chartP₂ r02 r03 (μ u)) := by
    rw [hxu, hyu, diag_combination]
  let Ωa := polarPart (s.dyad a)
  let Ωb := polarPart (s.dyad b)
  let Bm : Matrix (Fin 4) (Fin 4) F := !![0, 0, r02, r03; 0, 0, r12, r13; r02, r12, 0, 0; r03, r13, 0, 0]
  have hPc (m : F) : Pc m = Ωa + m • Bm + (m ^ 2 * δ) • Ωb := by
    simp only [Pc, Ωa, Ωb, dyad_eq, hxa, hya, hxb, hyb]
    exact chart_polar_decomp r02 r03 r12 r13 m
  have hμinj : Function.Injective μ := by
    intro u v huv
    by_contra hne
    have hne' : u.1 ≠ v.1 := fun e => hne (Subtype.ext e)
    apply s.polar_proportional_false hind hx hy h3 hsq u.2.2 v.2.2 hne' (ε u / ε v)
    rw [hω, hω, huv, smul_smul, div_mul_cancel₀ _ (hε v)]
  -- a label with nonzero parameter
  obtain ⟨u1, hu1⟩ : ∃ u1 : ι, μ u1 ≠ 0 := by
    by_contra! h0
    have h8 := hcard
    have hsub : Fintype.card ι ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro u v
      exact hμinj ((h0 u).trans (h0 v).symm)
    omega
  have hm1 : μ u1 * ε u1 ≠ 0 := mul_ne_zero hu1 (hε u1)
  let d0 : Vec 4 F := fun i => s.x t₀ i * s.y t₀ i
  let dB : Vec 4 F := (μ u1 * ε u1)⁻¹ • fun i => s.x u1.1 i * s.y u1.1 i
  have hdiag_a (i : Fin 4) : s.dyad a i i = 0 := by
    simp only [dyad, hxa, hya]; fin_cases i <;> simp
  have hdiag_b (i : Fin 4) : s.dyad b i i = 0 := by
    simp only [dyad, hxb, hyb]; fin_cases i <;> simp
  have hW (u : ι) : ∃ κ : F, (fun i => s.x u.1 i * s.y u.1 i) = (ε u * μ u) • dB + κ • d0 := by
    let γ := ε u * μ u * (μ u1 * ε u1)⁻¹
    let N : Matrix (Fin 4) (Fin 4) F := s.dyad u.1 - ε u • s.dyad a - (ε u * μ u ^ 2 * δ) • s.dyad b -
      γ • (s.dyad u1.1 - ε u1 • s.dyad a - (ε u1 * μ u1 ^ 2 * δ) • s.dyad b)
    have hN : N ∈ s.dyadSpan := by
      have hm (t : Fin 10) : s.dyad t ∈ s.dyadSpan := Submodule.subset_span ⟨t, rfl⟩
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hm _)
        (Submodule.smul_mem _ _ (hm _))) (Submodule.smul_mem _ _ (hm _)))
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hm _)
          (Submodule.smul_mem _ _ (hm _))) (Submodule.smul_mem _ _ (hm _))))
    have hγ : γ * (μ u1 * ε u1) = ε u * μ u := by
      simp only [γ]; rw [mul_assoc, inv_mul_cancel₀ hm1, mul_one]
    have hpN : polarPart N = 0 := by
      simp only [N, map_sub, map_smul, hω, hPc]
      change ε u • (Ωa + μ u • Bm + (μ u ^ 2 * δ) • Ωb) - ε u • Ωa - (ε u * μ u ^ 2 * δ) • Ωb -
        γ • (ε u1 • (Ωa + μ u1 • Bm + (μ u1 ^ 2 * δ) • Ωb) - ε u1 • Ωa -
          (ε u1 * μ u1 ^ 2 * δ) • Ωb) = 0
      have e : ε u • (Ωa + μ u • Bm + (μ u ^ 2 * δ) • Ωb) - ε u • Ωa - (ε u * μ u ^ 2 * δ) • Ωb -
        γ • (ε u1 • (Ωa + μ u1 • Bm + (μ u1 ^ 2 * δ) • Ωb) - ε u1 • Ωa -
          (ε u1 * μ u1 ^ 2 * δ) • Ωb) = (ε u * μ u - γ * (μ u1 * ε u1)) • Bm := by module
      rw [e, hγ, sub_self, zero_smul]
    obtain ⟨κ, hκ⟩ := s.polar_ker_mem_of_square hind hx hy h3 hsq hN hpN
    refine ⟨κ, funext fun i => ?_⟩
    have hz := hκ.1 i
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdiag_a, hdiag_b] at hz
    simp only [dB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d0]
    simp only [dyad] at hz
    linear_combination hz
  choose κ hκ using hW
  -- the chart equations at each label
  have hphi (u : ι) :
      ε u * (μ u ^ 2 * r12 * r02) = ε u * μ u * chartPhi₁ r02 r12 (μ u) dB +
        κ u * chartPhi₁ r02 r12 (μ u) d0 ∧
      ε u * (μ u ^ 2 * r13 * r03) = ε u * μ u * chartPhi₂ r03 r13 (μ u) dB +
        κ u * chartPhi₂ r03 r13 (μ u) d0 := by
    have hd := (hdiag u).symm.trans (hκ u)
    have hc := chartPhi_diag r02 r03 r12 r13 (μ u) (ε u) (p1 u * q1 u) (p2 u * q2 u)
    constructor
    · rw [← hc.1, hd, chartPhi₁_add, chartPhi₁_smul, chartPhi₁_smul]
      simp only [chartPhi₁_smul]
    · rw [← hc.2, hd, chartPhi₂_add, chartPhi₂_smul, chartPhi₂_smul]
      simp only [chartPhi₂_smul]
  -- polynomials
  let A1 : F[X] := C (r12 * r02) * X ^ 2 - C (dB 2) * X + C (r12 ^ 2 * dB 0 + r02 ^ 2 * dB 1) * X ^ 3
  let A2 : F[X] := C (r13 * r03) * X ^ 2 - C (dB 3) * X + C (r13 ^ 2 * dB 0 + r03 ^ 2 * dB 1) * X ^ 3
  let b10 := d0 2
  let b12 := -(r12 ^ 2 * d0 0 + r02 ^ 2 * d0 1)
  let b20 := d0 3
  let b22 := -(r13 ^ 2 * d0 0 + r03 ^ 2 * d0 1)
  let B1 : F[X] := C b10 + C b12 * X ^ 2
  let B2 : F[X] := C b20 + C b22 * X ^ 2
  have hA1 (m : F) : A1.eval m = m ^ 2 * r12 * r02 - m * chartPhi₁ r02 r12 m dB := by
    simp [A1, chartPhi₁]; ring
  have hA2 (m : F) : A2.eval m = m ^ 2 * r13 * r03 - m * chartPhi₂ r03 r13 m dB := by
    simp [A2, chartPhi₂]; ring
  have hB1 (m : F) : B1.eval m = chartPhi₁ r02 r12 m d0 := by
    simp [B1, b10, b12, chartPhi₁]; ring
  have hB2 (m : F) : B2.eval m = chartPhi₂ r03 r13 m d0 := by
    simp [B2, b20, b22, chartPhi₂]; ring
  have hrel1 (u : ι) : ε u * A1.eval (μ u) = κ u * B1.eval (μ u) := by
    rw [hA1, hB1]; linear_combination (hphi u).1
  have hrel2 (u : ι) : ε u * A2.eval (μ u) = κ u * B2.eval (μ u) := by
    rw [hA2, hB2]; linear_combination (hphi u).2
  have hH : A1 * B2 = A2 * B1 := by
    have hzero : A1 * B2 - A2 * B1 = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hμinj
      · intro u
        have h := mul_eq_zero.mp (show ε u * (A1 * B2 - A2 * B1).eval (μ u) = 0 by
          simp only [eval_sub, eval_mul]
          linear_combination (B2.eval (μ u)) * hrel1 u - (B1.eval (μ u)) * hrel2 u)
        exact h.resolve_left (hε u)
      · rw [hcard]
        have : (A1 * B2 - A2 * B1).natDegree ≤ 5 := by
          simp only [A1, A2, B1, B2]
          compute_degree
        omega
    exact sub_eq_zero.mp hzero
  -- the two equations have no common root
  have hd0 (i : Fin 4) : d0 i = c * s.x t₀ i ^ 2 := by
    simp only [d0, hc, Pi.smul_apply, smul_eq_mul]; ring
  have hcommon : ∀ m : F, B1.eval m = 0 → B2.eval m = 0 → False := by
    intro m h1 h2
    rw [hB1] at h1; rw [hB2] at h2
    simp only [chartPhi₁, chartPhi₂, hd0] at h1 h2
    apply hρ m
    apply mem_chart_of_sq
    · have : c * (s.x t₀ 2 ^ 2 - m ^ 2 * (r12 ^ 2 * s.x t₀ 0 ^ 2 + r02 ^ 2 * s.x t₀ 1 ^ 2)) = 0 := by
        linear_combination h1
      linear_combination (mul_eq_zero.mp this).resolve_left hc0
    · have : c * (s.x t₀ 3 ^ 2 - m ^ 2 * (r13 ^ 2 * s.x t₀ 0 ^ 2 + r03 ^ 2 * s.x t₀ 1 ^ 2)) = 0 := by
        linear_combination h2
      linear_combination (mul_eq_zero.mp this).resolve_left hc0
  have hΔ : b10 * b22 - b12 * b20 ≠ 0 := by
    intro hΔ0
    by_cases hb : b12 = 0 ∧ b22 = 0
    · apply hρ0
      obtain ⟨hb1, hb2⟩ := hb
      simp only [b12, b22, hd0, neg_eq_zero] at hb1 hb2
      have e1 : (r12 * s.x t₀ 0 + r02 * s.x t₀ 1) ^ 2 = 0 := by
        have : c * (r12 ^ 2 * s.x t₀ 0 ^ 2 + r02 ^ 2 * s.x t₀ 1 ^ 2) = 0 := by linear_combination hb1
        linear_combination (mul_eq_zero.mp this).resolve_left hc0 +
          (r12 * s.x t₀ 0 * r02 * s.x t₀ 1) * hc2
      have e2 : (r13 * s.x t₀ 0 + r03 * s.x t₀ 1) ^ 2 = 0 := by
        have : c * (r13 ^ 2 * s.x t₀ 0 ^ 2 + r03 ^ 2 * s.x t₀ 1 ^ 2) = 0 := by linear_combination hb2
        linear_combination (mul_eq_zero.mp this).resolve_left hc0 +
          (r13 * s.x t₀ 0 * r03 * s.x t₀ 1) * hc2
      have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
      have f2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2
      constructor
      · have : s.x t₀ 0 * (r12 * r03 - r02 * r13) = 0 := by
          linear_combination r03 * f1 - r02 * f2
        exact (mul_eq_zero.mp this).resolve_right hδ'
      · have : s.x t₀ 1 * (r12 * r03 - r02 * r13) = 0 := by
          linear_combination r12 * f2 - r13 * f1
        exact (mul_eq_zero.mp this).resolve_right hδ'
    · obtain ⟨m, hm1, hm2⟩ : ∃ m : F, B1.eval m = 0 ∧ B2.eval m = 0 := by
        by_cases hb12 : b12 = 0
        · have hb22 : b22 ≠ 0 := fun h => hb ⟨hb12, h⟩
          obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (-b20 / b22) (by norm_num : 0 < 2)
          refine ⟨m, ?_, ?_⟩
          · simp only [B1, eval_add, eval_C, eval_mul, eval_pow, eval_X, hb12, zero_mul, add_zero]
            have : b10 * b22 = 0 := by rw [hb12] at hΔ0; linear_combination hΔ0
            exact (mul_eq_zero.mp this).resolve_right hb22
          · simp only [B2, eval_add, eval_C, eval_mul, eval_pow, eval_X, hm]
            field_simp; ring
        · obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (-b10 / b12) (by norm_num : 0 < 2)
          refine ⟨m, ?_, ?_⟩
          · simp only [B1, eval_add, eval_C, eval_mul, eval_pow, eval_X, hm]
            field_simp; ring
          · simp only [B2, eval_add, eval_C, eval_mul, eval_pow, eval_X, hm]
            field_simp
            linear_combination -hΔ0
      exact hcommon m hm1 hm2
  have hdegA1 : A1.natDegree ≤ 3 := by simp only [A1]; compute_degree
  have hdegA2 : A2.natDegree ≤ 3 := by simp only [A2]; compute_degree
  obtain ⟨k0, k1, hk1, hk2⟩ := even_quadratic_quotient hΔ hdegA1 hdegA2 hH
  have hκlin (u : ι) : κ u = ε u * (k0 + k1 * μ u) := by
    have e1 : (κ u - ε u * (k0 + k1 * μ u)) * B1.eval (μ u) = 0 := by
      have := hrel1 u
      rw [show A1.eval (μ u) = (k0 + k1 * μ u) * B1.eval (μ u) by
        rw [hk1, eval_mul]; congr 1; simp] at this
      linear_combination -this
    have e2 : (κ u - ε u * (k0 + k1 * μ u)) * B2.eval (μ u) = 0 := by
      have := hrel2 u
      rw [show A2.eval (μ u) = (k0 + k1 * μ u) * B2.eval (μ u) by
        rw [hk2, eval_mul]; congr 1; simp] at this
      linear_combination -this
    by_contra hne
    have hne' : κ u - ε u * (k0 + k1 * μ u) ≠ 0 := sub_ne_zero.mpr hne
    exact hcommon (μ u) ((mul_eq_zero.mp e1).resolve_left hne') ((mul_eq_zero.mp e2).resolve_left hne')
  -- four labels become dependent
  obtain ⟨j⟩ : Nonempty (Fin 4 ↪ ι) := Function.Embedding.nonempty_of_card_le (by rw [hcard]; simp)
  let w : Fin 4 → Fin 3 → F := fun k => ![1, μ (j k), μ (j k) ^ 2]
  have hw : ¬ LinearIndependent F w := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hw
  have hS0 : ∑ k, g k = 0 := by
    have := congrFun hg 0; simpa [w] using this
  have hS1 : ∑ k, g k * μ (j k) = 0 := by
    have := congrFun hg 1; simpa [w] using this
  have hS2 : ∑ k, g k * μ (j k) ^ 2 = 0 := by
    have := congrFun hg 2; simpa [w] using this
  let G : Fin 10 → F := fun t => ∑ k, if (j k).1 = t then g k / ε (j k) else 0
  have hjinj : Function.Injective fun k => (j k).1 := fun k k' h => j.injective (Subtype.ext h)
  have hG (k : Fin 4) : G (j k).1 = g k / ε (j k) := by
    simp only [G]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; rw [if_neg (fun e => hk' (hjinj e))]
    · simp
  have hGsum : ∑ t, G t • s.dyad t = ∑ k, (g k / ε (j k)) • s.dyad (j k).1 := by
    simp only [G, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp
  have hpol0 : polarPart (∑ t, G t • s.dyad t) = 0 := by
    rw [hGsum, map_sum]
    simp only [map_smul, hω, hPc, smul_smul]
    have e (k : Fin 4) : (g k / ε (j k) * ε (j k)) • (Ωa + μ (j k) • Bm + (μ (j k) ^ 2 * δ) • Ωb) =
        g k • Ωa + (g k * μ (j k)) • Bm + (g k * μ (j k) ^ 2 * δ) • Ωb := by
      rw [div_mul_cancel₀ _ (hε (j k))]; module
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul, hS0, hS1, hS2,
      zero_smul, zero_mul, add_zero]
  have hdiag0 (i : Fin 4) : (∑ t, G t • s.dyad t) i i = 0 := by
    rw [hGsum, Matrix.sum_apply]
    have e (k : Fin 4) : ((g k / ε (j k)) • s.dyad (j k).1) i i =
        g k * μ (j k) * dB i + (g k * k0 + g k * μ (j k) * k1) * d0 i := by
      have hk := congrFun (hκ (j k)) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [Matrix.smul_apply, smul_eq_mul, dyad]
      rw [hk, hκlin]
      have he := hε (j k)
      field_simp
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hS1, zero_mul, zero_add]
    rw [hS0]; ring
  have halt : ∑ t, G t • s.dyad t ∈ altSubmodule F := by
    refine ⟨hdiag0, fun i i' => ?_⟩
    have := congrFun (congrFun hpol0 i) i'
    rw [polarPart_apply, Matrix.zero_apply] at this
    linear_combination this - ((∑ t, G t • s.dyad t) i' i) * hc2
  let T : Finset (Fin 10) := Finset.univ.image fun k => (j k).1
  have hT : T.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hGz := s.coeff_eq_zero_of_alt_four hind G halt T hT (fun t ht => by
    simp only [G]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro e
    exact ht (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, e⟩))
  have := hG k₀
  rw [hGz, Pi.zero_apply] at this
  exact hk₀ ((div_eq_zero_iff.mp this.symm).resolve_right (hε (j k₀)))

end RegularSide

end OctonionRank
