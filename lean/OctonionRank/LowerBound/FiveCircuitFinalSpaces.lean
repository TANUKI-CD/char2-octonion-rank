import OctonionRank.LowerBound.FiveCircuitFinalSetup

/-! Identities of the second compression: `P₂` projects onto `Z₂` and kills `p, c_k`; the eight
remaining labels compute `P₂ L_w` on `Y₂` for `w ∈ H`; and the adjugate inverts the compressed
slice up to the scalar `N(w) det m(w)`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

theorem phi_p (ff : FiveFinal sp x i j k) : ff.phiL (d.c e₂) = 0 := ff.hlam x ff.hxR

theorem ck_dot_z (ff : FiveFinal sp x i j k) : dot (d.c k) z = 0 := by
  obtain ⟨hkE, _, hk2⟩ := (sp.mem_core k).mp ff.hk
  exact sp.hz k hkE hk2

theorem mu0_ne (ff : FiveFinal sp x i j k) : ff.phiL (d.c k) ≠ 0 := ff.hμ

theorem dot_lin_left (t s : Vec 8 F) (a : F) (z' : Vec 8 F) :
    dot (t - a • s) z' = dot t z' - a * dot s z' := by
  rw [fiveCircuit_dot_comm, fiveCircuit_dot_comm t, fiveCircuit_dot_comm s]
  change dotLinear z' (t - a • s) = _
  rw [map_sub, map_smul]; rfl

theorem proj2_mem (ff : FiveFinal sp x i j k) (t : Vec 8 F) : ff.proj2 t ∈ ff.Z2 := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [FiveSparse.mem_V, proj2_apply, dot_lin_left, dot_lin_left, sp.hz2, ff.ck_dot_z]
    ring
  · rw [LinearMap.mem_ker, proj2_apply, map_sub, map_sub, map_smul, map_smul, ff.phi_p,
      smul_eq_mul, smul_eq_mul]
    field_simp [ff.mu0_ne]
    ring

theorem proj2_of_mem (ff : FiveFinal sp x i j k) {t : Vec 8 F} (ht : t ∈ ff.Z2) :
    ff.proj2 t = t := by
  have h1 : dot t z = 0 := (sp.mem_V t).mp ht.1
  have h2 : ff.phiL t = 0 := ht.2
  rw [proj2_apply, h1, h2, zero_smul, mul_zero, zero_smul, sub_zero, sub_zero]

theorem proj2_p (ff : FiveFinal sp x i j k) : ff.proj2 (d.c e₂) = 0 := by
  rw [proj2_apply, sp.hz2, ff.phi_p, mul_zero, zero_smul, one_smul, sub_self, sub_zero]

theorem proj2_ck (ff : FiveFinal sp x i j k) : ff.proj2 (d.c k) = 0 := by
  rw [proj2_apply, ff.ck_dot_z, zero_smul, sub_zero, inv_mul_cancel₀ ff.mu0_ne, one_smul,
    sub_self]

theorem mem_core2 (ff : FiveFinal sp x i j k) (s : Fin 18) :
    s ∈ ff.core2 ↔ s ∈ sp.core ∧ s ≠ i ∧ s ≠ j ∧ s ≠ k := by
  simp only [core2, Finset.mem_erase]
  tauto

theorem core2_card (ff : FiveFinal sp x i j k) : ff.core2.card = 8 := by
  have hi : i ∈ sp.core := ff.hi
  have hj : j ∈ sp.core.erase i := Finset.mem_erase.mpr ⟨ff.hji, ff.hj⟩
  have hk : k ∈ (sp.core.erase i).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm ff.hjk, Finset.mem_erase.mpr ⟨ff.hki, ff.hk⟩⟩
  change (((sp.core.erase i).erase j).erase k).card = 8
  rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
    sp.core_card]

/-- The input map on `Y₂`. -/
def inMap2 (ff : FiveFinal sp x i j k) : ff.Y2 →ₗ[F] (ff.core2 → F) :=
  LinearMap.pi fun s => (dotLinear (d.b s.1)).comp ff.Y2.subtype

/-- The projected output columns. -/
noncomputable def outMap2 (ff : FiveFinal sp x i j k) : (ff.core2 → F) →ₗ[F] ff.Z2 :=
  LinearMap.codRestrict ff.Z2 (ff.proj2 ∘ₗ (Pi.basisFun F ff.core2).constr F fun s => d.c s.1)
    (fun t => ff.proj2_mem _)

theorem outMap2_apply (ff : FiveFinal sp x i j k) (t : ff.core2 → F) :
    (ff.outMap2 t : Vec 8 F) = ff.proj2 (∑ s, t s • d.c s.1) := by
  simp [outMap2]

/-- The weights on `core₂`. -/
def wts2 (ff : FiveFinal sp x i j k) (w : Vec 8 F) : ff.core2 → F := fun s => dot (d.a s.1) w

theorem core2_sub (ff : FiveFinal sp x i j k) : ff.core2 ⊆ Finset.univ \ E := fun s hs =>
  sp.core_sub ((ff.mem_core2 s).mp hs).1

/-- **The second compressed slice.** -/
theorem slice2 (ff : FiveFinal sp x i j k) {w : Vec 8 F} (hw : w ∈ ff.H) (t : ff.Y2) :
    (ff.outMap2 (termDiagonal (ff.wts2 w) (ff.inMap2 t)) : Vec 8 F) = ff.proj2 (zorn w t) := by
  classical
  have hwW : w ∈ labelKernel d.a E := hw.1
  have hwi : dot (d.a i) w = 0 := hw.2
  have ht1 : dot (d.b e₁) (t : Vec 8 F) = 0 := t.2.1
  have htj : dot (d.b j) (t : Vec 8 F) = 0 := t.2.2
  rw [outMap2_apply, zorn_local_term_sum d (Finset.univ \ E) w t
    (fun s hs => (mem_labelKernel _ _ _).mp hwW s (by simpa using hs)), map_sum, map_sum]
  have hL : ∑ s : ff.core2, ff.proj2 ((termDiagonal (ff.wts2 w) (ff.inMap2 t)) s • d.c s.1) =
      ∑ s ∈ ff.core2, ff.proj2 ((dot (d.a s) w * dot (d.b s) t) • d.c s) :=
    Finset.sum_coe_sort ff.core2 (fun s => ff.proj2 ((dot (d.a s) w * dot (d.b s) t) • d.c s))
  rw [hL]
  apply Finset.sum_subset ff.core2_sub
  intro s hs hs2
  rw [map_smul]
  have hsE : s ∉ E := by simpa using hs
  by_cases h1 : s = e₁
  · rw [h1, ht1, mul_zero, zero_smul]
  by_cases h2 : s = e₂
  · rw [h2, ff.proj2_p, smul_zero]
  have hsc : s ∈ sp.core := (sp.mem_core s).mpr ⟨hsE, h1, h2⟩
  by_cases hsi : s = i
  · rw [hsi, hwi, zero_mul, zero_smul]
  by_cases hsj : s = j
  · rw [hsj, htj, mul_zero, zero_smul]
  by_cases hsk : s = k
  · rw [hsk, ff.proj2_ck, smul_zero]
  exact absurd ((ff.mem_core2 s).mpr ⟨hsc, hsi, hsj, hsk⟩) hs2

end FiveFinal

end OctonionRank
