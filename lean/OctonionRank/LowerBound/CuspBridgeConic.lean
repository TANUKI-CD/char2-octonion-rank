import OctonionRank.LowerBound.CuspSideData

/-! No conic relation among the diagonal roots of a side with a common factor.  For a side
`s` whose projected dyads factor through the common coordinates as
`(φ·xₜ)(ψ·yₜ) = (γφ·rₜ)(γψ·rₜ)` on `a^⊥`, and three independent covectors `φᵢ ⊥ a`, the
values `gᵢ(t) = γφᵢ·rₜ` satisfy no nonzero quadratic relation at all ten labels.
Off-diagonal coefficients die because the side forms are onto the alternating matrices;
diagonal coefficients die because `∑ qᵢᵢ gᵢ² = (∑ √qᵢᵢ gᵢ)²` in characteristic two. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A coefficient matrix killing the projected dyads of `φ` at every label is alternating. -/
theorem cuspBridge_alt_coeff [CharP F 2] (s : RegularSide F) {φ : Fin 3 → Vec 4 F}
    (hφ : LinearIndependent F φ) (D : Fin 3 → Fin 3 → F)
    (hD : ∀ t, ∑ i, ∑ j, D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t)) = 0) (k l : Fin 3) :
    D k l + D l k = 0 := by
  choose z hz using fun m => cuspSide_exists_dual hφ (Pi.single m 1)
  obtain ⟨v, hv⟩ := s.onto _ (wedge_isAlt (z k) (z l))
  have h : ∑ i, ∑ j, D i j * bil (s.A v) (φ i) (φ j) = 0 := by
    calc ∑ i, ∑ j, D i j * bil (s.A v) (φ i) (φ j)
        = ∑ i, ∑ j, ∑ t, dot (s.α t) v * (D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t))) := by
          simp only [s.bil_A, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i, ∑ t, ∑ j, dot (s.α t) v * (D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, dot (s.α t) v * ∑ i, ∑ j, D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t)) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun t _ => by rw [hD t, mul_zero]
  rw [hv] at h
  simp only [bil_wedge, dot_comm_vec (z l), dot_comm_vec (z k), hz, Pi.single_apply,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero] at h
  simp at h
  linear_combination h

/-- The diagonal roots `gᵢ(t) = γφᵢ·rₜ` of three independent covectors `φᵢ ⊥ a` satisfy no
nonzero quadratic relation at the ten labels, as soon as `γ` factors the projected dyads on
`a^⊥`. -/
theorem side_no_conic_core [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F)
    (s : RegularSide F) {a : Vec 4 F} (γ : Vec 4 F → Vec 4 F)
    (hγ : ∀ φ ψ, dot φ a = 0 → dot ψ a = 0 → ∀ t,
      dot φ (s.x t) * dot ψ (s.y t) = dot (γ φ) (P.r t) * dot (γ ψ) (P.r t))
    (φ : Fin 3 → Vec 4 F) (hφa : ∀ i, dot (φ i) a = 0) (hφ : LinearIndependent F φ) :
    ∀ a₁ b₁ c₁ d₁ e₁ f₁ : F, (∀ t,
      a₁ * dot (γ (φ 0)) (P.r t) ^ 2 + b₁ * dot (γ (φ 1)) (P.r t) ^ 2 +
        c₁ * dot (γ (φ 2)) (P.r t) ^ 2 +
        d₁ * (dot (γ (φ 0)) (P.r t) * dot (γ (φ 1)) (P.r t)) +
        e₁ * (dot (γ (φ 0)) (P.r t) * dot (γ (φ 2)) (P.r t)) +
        f₁ * (dot (γ (φ 1)) (P.r t) * dot (γ (φ 2)) (P.r t)) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ d₁ = 0 ∧ e₁ = 0 ∧ f₁ = 0 := by
  intro a₁ b₁ c₁ d₁ e₁ f₁ hrel
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set g : Fin 10 → Fin 3 → F := fun t i => dot (γ (φ i)) (P.r t) with hg
  have hgg : ∀ t i j, dot (φ i) (s.x t) * dot (φ j) (s.y t) = g t i * g t j :=
    fun t i j => hγ _ _ (hφa i) (hφa j) t
  -- off-diagonal coefficients
  let D : Fin 3 → Fin 3 → F := ![![a₁, d₁, e₁], ![0, b₁, f₁], ![0, 0, c₁]]
  have hD : ∀ t, ∑ i, ∑ j, D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t)) = 0 := by
    intro t
    simp only [hgg, Fin.sum_univ_three, D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hrel t
  have hd : d₁ = 0 := by simpa [D] using cuspBridge_alt_coeff s hφ D hD 0 1
  have he : e₁ = 0 := by simpa [D] using cuspBridge_alt_coeff s hφ D hD 0 2
  have hf : f₁ = 0 := by simpa [D] using cuspBridge_alt_coeff s hφ D hD 1 2
  -- diagonal coefficients
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (![a₁, b₁, c₁] i) (by norm_num : 0 < 2)
  have hlin : ∀ t, ∑ i, w i * g t i = 0 := by
    intro t
    apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    have h0 := hw 0
    have h1 := hw 1
    have h2' := hw 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2'
    have ht := hrel t
    rw [hd, he, hf] at ht
    rw [Fin.sum_univ_three]
    linear_combination ht + h0 * g t 0 ^ 2 + h1 * g t 1 ^ 2 + h2' * g t 2 ^ 2 +
      (w 0 * g t 0 * (w 1 * g t 1) + w 0 * g t 0 * (w 2 * g t 2) +
        w 1 * g t 1 * (w 2 * g t 2)) * h2
  have hw0 : ∀ k, w k = 0 := by
    intro k
    have h := cuspBridge_alt_coeff s hφ (fun i j => if j = k + 1 then w i else 0) (by
      intro t
      have hz : ∑ i, ∑ j, (if j = k + 1 then w i else 0) *
          (dot (φ i) (s.x t) * dot (φ j) (s.y t)) = (∑ i, w i * g t i) * g t (k + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (k + 1)]
        · simp only [ite_true, hgg]; ring
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hz, hlin t, zero_mul]) k (k + 1)
    have hne : k ≠ k + 1 := by fin_cases k <;> decide
    simpa [hne] using h
  have hsq : ∀ i, ![a₁, b₁, c₁] i = 0 := fun i => by rw [← hw i, hw0 i]; simp
  exact ⟨by simpa using hsq 0, by simpa using hsq 1, by simpa using hsq 2, hd, he, hf⟩

/-- A side with a common factor `a`: the diagonal roots `gᵢ(t) = γφᵢ·rₜ` of three independent
covectors `φᵢ ⊥ a` satisfy no nonzero quadratic relation at the ten labels.  The hypotheses
`_hα`, `_ha`, `_hcf` are not needed (see `side_no_conic_core`). -/
theorem side_no_conic [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) (s : RegularSide F)
    (_hα : s.α = P.α) {a : Vec 4 F} (_ha : a ≠ 0)
    (_hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (γ : Vec 4 F → Vec 4 F)
    (hγ : ∀ φ ψ, dot φ a = 0 → dot ψ a = 0 → ∀ t,
      dot φ (s.x t) * dot ψ (s.y t) = dot (γ φ) (P.r t) * dot (γ ψ) (P.r t))
    (φ : Fin 3 → Vec 4 F) (hφa : ∀ i, dot (φ i) a = 0) (hφ : LinearIndependent F φ) :
    ∀ a₁ b₁ c₁ d₁ e₁ f₁ : F, (∀ t,
      a₁ * dot (γ (φ 0)) (P.r t) ^ 2 + b₁ * dot (γ (φ 1)) (P.r t) ^ 2 +
        c₁ * dot (γ (φ 2)) (P.r t) ^ 2 +
        d₁ * (dot (γ (φ 0)) (P.r t) * dot (γ (φ 1)) (P.r t)) +
        e₁ * (dot (γ (φ 0)) (P.r t) * dot (γ (φ 2)) (P.r t)) +
        f₁ * (dot (γ (φ 1)) (P.r t) * dot (γ (φ 2)) (P.r t)) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ d₁ = 0 ∧ e₁ = 0 ∧ f₁ = 0 :=
  side_no_conic_core P s γ hγ φ hφa hφ

end OctonionRank
