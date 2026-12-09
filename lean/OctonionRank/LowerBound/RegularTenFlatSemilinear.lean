import OctonionRank.LowerBound.RegularTenFlatCoplanar

/-! Fixed vectors of the Frobenius-twisted map `f ↦ G f` against `f ↦ f^[2]` on a
three-dimensional space in characteristic two. Relative to a basis of fixed vectors,
every fixed vector has binary coordinates. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Coordinatewise square of a vector. -/
def vsq {n : ℕ} (v : Fin n → F) : Fin n → F := fun i => v i ^ 2

theorem vsq_sum_smul [CharP F 2] {n m : ℕ} (c : Fin m → F) (b : Fin m → Fin n → F) :
    vsq (∑ k, c k • b k) = ∑ k, c k ^ 2 • vsq (b k) := by
  funext i
  simp only [vsq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  rw [sum_pow_char 2 Finset.univ]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vsq_eq_zero {n : ℕ} {v : Fin n → F} (h : vsq v = 0) : v = 0 := by
  funext i
  have := congrFun h i
  simp only [vsq, Pi.zero_apply] at this
  exact pow_eq_zero_iff (by norm_num) |>.mp this

theorem vsq_smul {n : ℕ} (c : F) (v : Fin n → F) : vsq (c • v) = c ^ 2 • vsq v := by
  funext i; simp [vsq, mul_pow]

/-- A nonzero vector orthogonal to a proper subspace of `Fⁿ`. -/
theorem exists_dot_orthogonal_vec {n : ℕ} (H : Submodule F (Vec n F)) (hH : finrank F H < n) :
    ∃ l : Vec n F, l ≠ 0 ∧ ∀ h ∈ H, dot l h = 0 := by
  have hlt : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hH
    omega
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨fun i => f (Pi.single i 1), ?_, fun h hh => ?_⟩
  · intro h0
    apply hf
    refine LinearMap.ext fun v => ?_
    rw [linear_apply_eq_dot, h0]
    simp [dot]
  · rw [← linear_apply_eq_dot]
    have : f h ∈ H.map f := Submodule.mem_map_of_mem hh
    rw [hmap] at this
    exact this

/-- Frobenius preserves linear independence over an algebraically closed field. -/
theorem vsq_linearIndependent [CharP F 2] [IsAlgClosed F] {n m : ℕ} {b : Fin m → Fin n → F}
    (hb : LinearIndependent F b) : LinearIndependent F (fun k => vsq (b k)) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro d hd
  let e : Fin m → F := fun k =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (d k) (by norm_num : 0 < 2))
  have he (k : Fin m) : e k ^ 2 = d k :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (d k) (by norm_num : 0 < 2))
  have hz : ∑ k, e k • b k = 0 := by
    apply vsq_eq_zero
    rw [vsq_sum_smul]
    simp only [he]
    exact hd
  intro k
  rw [← he k, hb e hz k]
  ring

/-- Fixed vectors have binary coordinates relative to a basis of fixed vectors. -/
theorem frobenius_fixed_binary [CharP F 2] [IsAlgClosed F] (G : Matrix (Fin 3) (Fin 3) F)
    {b : Fin 3 → Fin 3 → F} (hb : LinearIndependent F b) (hfix : ∀ k, G.mulVec (b k) = vsq (b k))
    {f : Fin 3 → F} (hf : G.mulVec f = vsq f) :
    ∃ c : Fin 3 → F, (∀ k, c k = 0 ∨ c k = 1) ∧ f = ∑ k, c k • b k := by
  have hspan : Submodule.span F (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb]
    simp
  have hf' : f ∈ Submodule.span F (Set.range b) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf'
  refine ⟨c, ?_, hc.symm⟩
  have hG : G.mulVec f = ∑ k, c k • vsq (b k) := by
    rw [← hc, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hfix k]
  have hS : vsq f = ∑ k, c k ^ 2 • vsq (b k) := by rw [← hc, vsq_sum_smul]
  have hdiff : ∑ k, (c k - c k ^ 2) • vsq (b k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hG, ← hS, hf, sub_self]
  have hli : LinearIndependent F (fun k => vsq (b k)) := vsq_linearIndependent hb
  have hz := Fintype.linearIndependent_iff.mp hli (fun k => c k - c k ^ 2) hdiff
  intro k
  have h1 : c k - c k ^ 2 = 0 := hz k
  have h' : c k * (1 - c k) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr (by linear_combination -h)

end OctonionRank
