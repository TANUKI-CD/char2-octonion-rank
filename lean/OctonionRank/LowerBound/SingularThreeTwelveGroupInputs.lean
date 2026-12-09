import OctonionRank.LowerBound.SingularThreeTwelveWidePencils

/-! Inputs supported on a group of proportional local labels. If the local second factors of a
second input vanish outside a set of labels whose restricted first forms are all proportional to
one nonzero form, the input lies in the scalar block. The output covector version lands in the
vector co-block. A set of at least four labels with proportional first forms cannot occur. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

theorem stt_canonical_mulVec_e (k : Fin 3) :
    (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec (Pi.single k 1) =
      Pi.single (Fin.castLE (by omega) k) 1 := by
  rw [canonicalSingularThree_mulVec]
  funext j
  fin_cases k <;> fin_cases j <;> simp

/-- Proportionality of the restricted first forms on a label set to a form `ℓ`. -/
def ProportionalOn (J : Finset (Fin 18)) (ℓ : Vec 3 F →ₗ[F] F) : Prop :=
  ∀ i (hi : i ∈ canonicalLocal d), i ∈ J → ∃ s : F, localForm d ⟨i, hi⟩ = s • ℓ

/-- Products of the canonical space with a second input supported on a proportional set are
multiples of one vector. -/
theorem stt_group_product_rank_one (J : Finset (Fin 18)) (ℓ : Vec 3 F →ₗ[F] F)
    (hJ : ProportionalOn d J ℓ) (y : Vec 8 F)
    (hy : ∀ i ∈ canonicalLocal d, i ∉ J → dot (d.b i) y = 0) :
    ∃ M : Vec 8 F, ∀ v : Vec 3 F,
      zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) y = ℓ v • M := by
  classical
  let σ (i : canonicalLocal d) : F := if h : i.1 ∈ J then (hJ i.1 i.2 h).choose else 0
  refine ⟨∑ i : canonicalLocal d, (σ i * dot (d.b i.1) y) • d.c i.1, fun v => ?_⟩
  have h := congrArg (fun f => f y) (local_factorization d v)
  simp only [LinearMap.comp_apply] at h
  change zorn _ y = _ at h
  rw [h, localOutput_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  change localForm d i v * dot (d.b i.1) y = ℓ v * (σ i * dot (d.b i.1) y)
  by_cases hi : i.1 ∈ J
  · set s := (hJ i.1 i.2 hi).choose with hsdef
    have hs : localForm d ⟨i.1, i.2⟩ = s • ℓ := (hJ i.1 i.2 hi).choose_spec
    have hσ : σ i = s := by simp [σ, hi, hsdef]
    have hv : localForm d i v = s * ℓ v := by
      rw [show localForm d i = localForm d ⟨i.1, i.2⟩ from rfl, hs]; rfl
    rw [hσ, hv]
    ring
  · rw [hy i.1 i.2 hi]; ring

theorem stt_cancel {l x : F} (hl : l ≠ 0) (h : l * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hl

/-- Rank one products of `e₀,e₁,e₂` with a second input force the scalar block. -/
theorem stt_rank_one_scalar (y M : Vec 8 F) (l0 l1 l2 : F) (hl : l0 ≠ 0 ∨ l1 ≠ 0 ∨ l2 ≠ 0)
    (h0 : zorn (Pi.single 0 1 : Vec 8 F) y = l0 • M) (h1 : zorn (Pi.single 1 1 : Vec 8 F) y = l1 • M)
    (h2 : zorn (Pi.single 2 1 : Vec 8 F) y = l2 • M) :
    y ∈ (sttScalarBlock : Submodule F (Vec 8 F)) := by
  have R01 : l1 • zorn (Pi.single 0 1 : Vec 8 F) y = l0 • zorn (Pi.single 1 1 : Vec 8 F) y := by
    rw [h0, h1, smul_smul, smul_smul, mul_comm]
  have R02 : l2 • zorn (Pi.single 0 1 : Vec 8 F) y = l0 • zorn (Pi.single 2 1 : Vec 8 F) y := by
    rw [h0, h2, smul_smul, smul_smul, mul_comm]
  have R12 : l2 • zorn (Pi.single 1 1 : Vec 8 F) y = l1 • zorn (Pi.single 2 1 : Vec 8 F) y := by
    rw [h1, h2, smul_smul, smul_smul, mul_comm]
  have p1 := congrFun R01 1; have p2 := congrFun R01 2; have p3 := congrFun R01 3
  have p5 := congrFun R01 5; have p6 := congrFun R01 6
  have q1 := congrFun R02 1; have q2 := congrFun R02 2; have q3 := congrFun R02 3
  have q4 := congrFun R02 4; have q6 := congrFun R02 6
  have r1 := congrFun R12 1; have r2 := congrFun R12 2; have r4 := congrFun R12 4
  have r5 := congrFun R12 5; have r6 := congrFun R12 6
  simp [zorn] at p1 p2 p3 p5 p6 q1 q2 q3 q4 q6 r1 r2 r4 r5 r6
  have y3 : y 3 = 0 := by
    rcases hl with hl | hl | hl
    · rcases q4 with h | h; exact absurd h hl; exact h
    · rcases p3 with h | h; exact absurd h hl; exact h
    · rcases q3 with h | h; exact absurd h hl; exact h
  have key : y 1 = 0 ∧ y 2 = 0 ∧ y 7 = 0 := by
    rcases hl with hl | hl | hl
    · have y1 : y 1 = 0 := by rcases q6 with h | h; exact absurd h hl; exact h
      have y2 : y 2 = 0 := by rcases p6 with h | h; exact absurd h hl; exact h
      have y7 : y 7 = 0 := by rw [y1, mul_zero] at p1; exact stt_cancel hl p1.symm
      exact ⟨y1, y2, y7⟩
    · have y2 : y 2 = 0 := by rcases p2 with h | h; exact absurd h hl; exact h
      have y7 : y 7 = 0 := by rcases r2 with h | h; exact absurd h hl; exact h
      have y1 : y 1 = 0 := by rw [y7, mul_zero] at p1; exact stt_cancel hl p1
      exact ⟨y1, y2, y7⟩
    · have y1 : y 1 = 0 := by rcases q1 with h | h; exact absurd h hl; exact h
      have y7 : y 7 = 0 := by rcases r1 with h | h; exact absurd h hl; exact h
      have y2 : y 2 = 0 := by rw [y7, mul_zero] at q2; exact stt_cancel hl q2
      exact ⟨y1, y2, y7⟩
  obtain ⟨y1, y2, y7⟩ := key
  intro j hj
  fin_cases hj <;> simp [y1, y2, y3, y7]

theorem stt_form_nonzero_coord (ℓ : Vec 3 F →ₗ[F] F) (hℓ : ℓ ≠ 0) :
    ℓ (Pi.single 0 1) ≠ 0 ∨ ℓ (Pi.single 1 1) ≠ 0 ∨ ℓ (Pi.single 2 1) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hℓ
  apply LinearMap.ext
  intro v
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    funext j; fin_cases j <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
  simp [hc.1, hc.2.1, hc.2.2]

/-- A second input supported on a proportional set lies in the scalar block. -/
theorem stt_group_input_scalarBlock (J : Finset (Fin 18)) (ℓ : Vec 3 F →ₗ[F] F) (hℓ : ℓ ≠ 0)
    (hJ : ProportionalOn d J ℓ) (y : Vec 8 F)
    (hy : ∀ i ∈ canonicalLocal d, i ∉ J → dot (d.b i) y = 0) :
    y ∈ (sttScalarBlock : Submodule F (Vec 8 F)) := by
  obtain ⟨M, hM⟩ := stt_group_product_rank_one d J ℓ hJ y hy
  have h0 := hM (Pi.single 0 1); have h1 := hM (Pi.single 1 1); have h2 := hM (Pi.single 2 1)
  rw [stt_canonical_mulVec_e] at h0 h1 h2
  exact stt_rank_one_scalar y M _ _ _ (stt_form_nonzero_coord ℓ hℓ) h0 h1 h2

/-- Contractions of the canonical space with an output covector supported on a proportional set
factor through one form. -/
theorem stt_group_covector_rank_one (J : Finset (Fin 18)) (ℓ : Vec 3 F →ₗ[F] F)
    (hJ : ProportionalOn d J ℓ) (ζ : Vec 8 F)
    (hζ : ∀ i ∈ canonicalLocal d, i ∉ J → dot (d.c i) ζ = 0) :
    ∃ g : Vec 8 F → F, ∀ (v : Vec 3 F) (y : Vec 8 F),
      dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) y) ζ = ℓ v * g y := by
  classical
  let σ (i : canonicalLocal d) : F := if h : i.1 ∈ J then (hJ i.1 i.2 h).choose else 0
  refine ⟨fun y => ∑ i : canonicalLocal d, σ i * dot (d.b i.1) y * dot (d.c i.1) ζ, fun v y => ?_⟩
  have h := congrArg (fun f => f y) (local_factorization d v)
  simp only [LinearMap.comp_apply] at h
  change zorn _ y = _ at h
  rw [h, localOutput_apply]
  rw [show dot (∑ i : canonicalLocal d, termDiagonal (fun i => localForm d i v) (localSecond d y) i
      • d.c i.1) ζ = ∑ i : canonicalLocal d, termDiagonal (fun i => localForm d i v)
        (localSecond d y) i * dot (d.c i.1) ζ by
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun o _ => by ring))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change localForm d i v * dot (d.b i.1) y * dot (d.c i.1) ζ =
    ℓ v * (σ i * dot (d.b i.1) y * dot (d.c i.1) ζ)
  by_cases hi : i.1 ∈ J
  · set s := (hJ i.1 i.2 hi).choose with hsdef
    have hs : localForm d ⟨i.1, i.2⟩ = s • ℓ := (hJ i.1 i.2 hi).choose_spec
    have hσ : σ i = s := by simp [σ, hi, hsdef]
    have hv : localForm d i v = s * ℓ v := by
      rw [show localForm d i = localForm d ⟨i.1, i.2⟩ from rfl, hs]; rfl
    rw [hσ, hv]
    ring
  · rw [hζ i.1 i.2 hi]; ring

/-- An output covector supported on a proportional set lies in the vector co-block. -/
theorem stt_group_covector_vectorCoBlock (J : Finset (Fin 18)) (ℓ : Vec 3 F →ₗ[F] F) (hℓ : ℓ ≠ 0)
    (hJ : ProportionalOn d J ℓ) (ζ : Vec 8 F)
    (hζ : ∀ i ∈ canonicalLocal d, i ∉ J → dot (d.c i) ζ = 0) :
    ζ ∈ (sttVectorCoBlock : Submodule F (Vec 8 F)) := by
  obtain ⟨g, hg⟩ := stt_group_covector_rank_one d J ℓ hJ ζ hζ
  have hl := stt_form_nonzero_coord ℓ hℓ
  set l0 := ℓ (Pi.single 0 1); set l1 := ℓ (Pi.single 1 1); set l2 := ℓ (Pi.single 2 1)
  have f (k : Fin 3) (y : Vec 8 F) := hg (Pi.single k 1) y
  have rel (j k : Fin 3) (y : Vec 8 F) :
      ℓ (Pi.single j 1) * dot (zorn (Pi.single (Fin.castLE (by omega) k) 1 : Vec 8 F) y) ζ =
        ℓ (Pi.single k 1) * dot (zorn (Pi.single (Fin.castLE (by omega) j) 1 : Vec 8 F) y) ζ := by
    have hk := f k y; have hj := f j y
    rw [stt_canonical_mulVec_e] at hk hj
    rw [hk, hj]; ring
  have A1 := rel 1 0 (Pi.single 0 1); have A2 := rel 2 0 (Pi.single 0 1)
  have A0 := rel 0 1 (Pi.single 4 1)
  have B1 := rel 1 0 (Pi.single 1 1); have B2 := rel 2 0 (Pi.single 1 1)
  have B3 := rel 2 1 (Pi.single 1 1)
  have C0 := rel 0 1 (Pi.single 7 1); have C1 := rel 0 2 (Pi.single 7 1)
  have C2 := rel 2 1 (Pi.single 7 1)
  have D0 := rel 1 0 (Pi.single 2 1); have D1 := rel 2 0 (Pi.single 2 1)
  have D2 := rel 2 1 (Pi.single 2 1)
  simp [zorn, dot, Fin.sum_univ_succ] at A0 A1 A2 B1 B2 B3 C0 C1 C2 D0 D1 D2
  have z0 : ζ 0 = 0 := by
    rcases hl with hl | hl | hl
    · rcases A0 with h | h; exact absurd h hl; exact h
    · rcases A1 with h | h; exact absurd h hl; exact h
    · rcases A2 with h | h; exact absurd h hl; exact h
  have key : ζ 1 = 0 ∧ ζ 2 = 0 ∧ ζ 6 = 0 := by
    rcases hl with hl | hl | hl
    · have z1 : ζ 1 = 0 := by rcases C0 with h | h; exact absurd h hl; exact h
      have z2 : ζ 2 = 0 := by rcases C1 with h | h; exact absurd h hl; exact h
      have z6 : ζ 6 = 0 := by rw [z2, mul_zero] at D0; exact stt_cancel hl D0.symm
      exact ⟨z1, z2, z6⟩
    · have z1 : ζ 1 = 0 := by rcases B1 with h | h; exact absurd h hl; exact h
      have z6 : ζ 6 = 0 := by rcases B3 with h | h; exact absurd h hl; exact h
      have z2 : ζ 2 = 0 := by rw [z6, mul_zero] at D0; exact stt_cancel hl D0
      exact ⟨z1, z2, z6⟩
    · have z2 : ζ 2 = 0 := by rcases D1 with h | h; exact absurd h hl; exact h
      have z6 : ζ 6 = 0 := by rcases D2 with h | h; exact absurd h hl; exact h
      have z1 : ζ 1 = 0 := by rw [z6, mul_zero] at B2; exact stt_cancel hl (by simpa using B2)
      exact ⟨z1, z2, z6⟩
  obtain ⟨z1, z2, z6⟩ := key
  intro j hj
  fin_cases hj <;> simp [z0, z1, z2, z6]

end Canonical

end OctonionRank
