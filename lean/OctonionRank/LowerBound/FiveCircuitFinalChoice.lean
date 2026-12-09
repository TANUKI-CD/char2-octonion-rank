import OctonionRank.LowerBound.FiveCircuitGroups
import OctonionRank.LowerBound.FiveCircuitSchurCount

/-! The labels `j, k` of the final compression in the exclusion of five-circuits.

At a nonzero radical input `x` with `λ(x) = 0`, put `u₀ = L̄_x p` and `φ = q ∘ L̄_x`. For a core
label `i` vanishing at `x`, the vector `u₀` and the covector `φ` are not supported on `i` alone
among the core labels, and `φ(A_w u₀) = 0` on `W`. Hence there are distinct core labels
`j, k ≠ i` with `β_j(u₀) ≠ 0` and `φ(c_k) ≠ 0`. These arguments do not use `λ = 0` away from
the radical. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem fiveCircuit_dot_add_right {n : ℕ} (a x x' : Vec n F) : dot a (x + x') = dot a x + dot a x' := by
  change dotLinear a (x + x') = _
  rw [map_add]; rfl

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

theorem zdot_W (sp : FiveSparse d E u v e₁ e₂ y z) {w : Vec 8 F} (hw : w ∈ labelKernel d.a E)
    (s : Vec 8 F) : dot (zorn w s) z = dot (d.a e₂) w * dot (d.b e₂) s := by
  rw [zorn_local_term_sum d (Finset.univ \ E) w s (fun i hi => sp.fr.outside i hi w hw),
    fiveCircuit_dot_sum_left, Finset.sum_eq_single e₂]
  · rw [sp.hz2, mul_one]
  · intro t ht hte
    rw [sp.hz t (by simpa using ht) hte, mul_zero]
  · intro h; exact absurd (by simpa using sp.h2E) h

theorem yprod_W (sp : FiveSparse d E u v e₁ e₂ y z) {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) :
    zorn w y = dot (d.a e₁) w • d.c e₁ := by
  rw [zorn_local_term_sum d (Finset.univ \ E) w y (fun i hi => sp.fr.outside i hi w hw),
    Finset.sum_eq_single e₁]
  · rw [sp.hy1, mul_one]
  · intro t ht hte
    rw [sp.hy t (by simpa using ht) hte, mul_zero, zero_smul]
  · intro h; exact absurd (by simpa using sp.h1E) h

/-- `α_{e₂}(w) β_{e₂}(L̄_w t) = N(w) z(t)` on `W`. -/
theorem e2_identity (sp : FiveSparse d E u v e₁ e₂ y z) {w : Vec 8 F}
    (hw : w ∈ labelKernel d.a E) (t : Vec 8 F) :
    dot (d.a e₂) w * dot (d.b e₂) (zorn (zornConjugate w) t) = zornNorm w * dot t z := by
  rw [← sp.zdot_W hw, zorn_left_conjugate, fiveCircuit_dot_comm, fiveCircuit_dot_smul_right,
    fiveCircuit_dot_comm z t]

/-- `α_{e₁}(w) q(L̄_w c_{e₁}) = N(w)` on `W`. -/
theorem e1_identity (sp : FiveSparse d E u v e₁ e₂ y z) {w : Vec 8 F}
    (hw : w ∈ labelKernel d.a E) :
    dot (d.a e₁) w * dot (d.b e₁) (zorn (zornConjugate w) (d.c e₁)) = zornNorm w := by
  have h := congrArg (fun t => dot (d.b e₁) (zorn (zornConjugate w) t)) (sp.yprod_W hw)
  simp only [zorn_conjugate_left, zorn_smul_right, fiveCircuit_dot_smul_right, sp.hy1,
    mul_one] at h
  exact h.symm

/-- A null frame vector at which `e₂` is nonzero. -/
theorem e2_frame (sp : FiveSparse d E u v e₁ e₂ y z) :
    ∃ h ∈ labelKernel d.a E, zornNorm h = 0 ∧ dot (d.a e₂) h ≠ 0 := by
  rcases sp.halves with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact ⟨u, sp.fr.hu, sp.fr.hu0, (sp.fr.swap.half_label_facts e₂ sp.h2E h2).2.2⟩
  · exact ⟨v, sp.fr.hv, sp.fr.hv0, (sp.fr.half_label_facts e₂ sp.h2E h2).2.2⟩

theorem e1_frame (sp : FiveSparse d E u v e₁ e₂ y z) :
    ∃ h ∈ labelKernel d.a E, zornNorm h = 0 ∧ dot (d.a e₁) h ≠ 0 := by
  rcases sp.halves with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨v, sp.fr.hv, sp.fr.hv0, (sp.fr.half_label_facts e₁ sp.h1E h1).2.2⟩
  · exact ⟨u, sp.fr.hu, sp.fr.hu0, (sp.fr.swap.half_label_facts e₁ sp.h1E h1).2.2⟩

section Root

variable (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
  (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v)
include sp hxR

theorem polar_radical_null_frame {h : Vec 8 F} (hh : h ∈ labelKernel d.a E) (hh0 : zornNorm h = 0) :
    zornNorm (x + h) = 0 := by
  rw [zornNorm_add, sp.sing x hxR, hh0, sp.fr.rad x hxR h hh]; ring

/-- `β_{e₂}(L̄_x p) = 0`. -/
theorem e2_u0 : dot (d.b e₂) (zorn (zornConjugate x) (d.c e₂)) = 0 := by
  obtain ⟨h, hh, hh0, hne⟩ := sp.e2_frame
  have hxW := sp.fr.radical_le hxR
  have hx2 := (sp.lam_x_facts hxR).2
  have e1 := sp.e2_identity hh (d.c e₂)
  rw [hh0, zero_mul] at e1
  have hb1 : dot (d.b e₂) (zorn (zornConjugate h) (d.c e₂)) = 0 :=
    (mul_eq_zero.mp e1).resolve_left hne
  have hxh : x + h ∈ labelKernel d.a E := (labelKernel d.a E).add_mem hxW hh
  have e2 := sp.e2_identity hxh (d.c e₂)
  rw [sp.polar_radical_null_frame hxR hh hh0, zero_mul] at e2
  have hα : dot (d.a e₂) (x + h) ≠ 0 := by
    rw [fiveCircuit_dot_add_right, hx2, zero_add]
    exact hne
  have hb2 := (mul_eq_zero.mp e2).resolve_left hα
  have hsplit := conj_left_add_smul x h (d.c e₂) 1
  rw [one_smul, one_smul] at hsplit
  rw [hsplit, fiveCircuit_dot_add_right, hb1, add_zero] at hb2
  exact hb2

/-- `q(L̄_x c_{e₁}) = 0`. -/
theorem e1_phi : dot (d.b e₁) (zorn (zornConjugate x) (d.c e₁)) = 0 := by
  obtain ⟨h, hh, hh0, hne⟩ := sp.e1_frame
  have hxW := sp.fr.radical_le hxR
  have hx1 := (sp.lam_x_facts hxR).1
  have e1 := sp.e1_identity hh
  rw [hh0] at e1
  have hb1 : dot (d.b e₁) (zorn (zornConjugate h) (d.c e₁)) = 0 :=
    (mul_eq_zero.mp e1).resolve_left hne
  have hxh : x + h ∈ labelKernel d.a E := (labelKernel d.a E).add_mem hxW hh
  have e2 := sp.e1_identity hxh
  rw [sp.polar_radical_null_frame hxR hh hh0] at e2
  have hα : dot (d.a e₁) (x + h) ≠ 0 := by
    rw [fiveCircuit_dot_add_right, hx1, zero_add]
    exact hne
  have hb2 := (mul_eq_zero.mp e2).resolve_left hα
  have hsplit := conj_left_add_smul x h (d.c e₁) 1
  rw [one_smul, one_smul] at hsplit
  rw [hsplit, fiveCircuit_dot_add_right, hb1, add_zero] at hb2
  exact hb2

/-- `u₀ = L̄_x p ≠ 0`. -/
theorem u0_ne_zero (hx : x ≠ 0) : zorn (zornConjugate x) (d.c e₂) ≠ 0 := by
  intro h0
  have hxc : zornConjugate x ≠ 0 := zornConjugate_ne_zero' hx
  have hx0 : zornNorm x = 0 := sp.sing x hxR
  have hxc0 : zornNorm (zornConjugate x) = 0 := by rw [zornNorm_conjugate, hx0]
  have hK : LinearMap.ker (zornLeft (zornConjugate x)) = LinearMap.range (zornLeft x) := by
    have := zornLeft_ker_eq_range_conjugate hxc hxc0
    rwa [zornConjugate_involutive] at this
  have hmem : d.c e₂ ∈ LinearMap.range (zornLeft x) := by rw [← hK]; exact h0
  obtain ⟨t, ht⟩ := hmem
  have := sp.z_kills_radical_products hxR t
  change dot (zorn x t) z = 0 at this
  rw [show zorn x t = d.c e₂ from ht, sp.hz2] at this
  exact one_ne_zero this

/-- The covector `φ = q L̄_x` is nonzero. -/
theorem phi_ne_zero (hx : x ≠ 0) :
    ∃ t, dot (d.b e₁) (zorn (zornConjugate x) t) = 1 := by
  obtain ⟨t₀, ht₀⟩ := exists_polar_eq_one hx
  refine ⟨zorn t₀ y, ?_⟩
  have e := zorn_polarized_composition x t₀ y
  rw [sp.y_in_radical_kernel hxR, zorn_zero_right, add_zero, ht₀, one_smul] at e
  rw [e, sp.hy1]

/-- A regular vector in the hyperplane of a core label. -/
theorem regular_in_hyper (i : Fin 18) (hi : i ∈ sp.core) :
    ∃ h ∈ labelKernel d.a E ⊓ LinearMap.ker (dotLinear (d.a i)), zornNorm h = 1 ∧
      zornNorm (x + h) = 1 := by
  obtain ⟨r, hr, hne⟩ := sp.core_nonzero_on_radical i hi
  set r₁ := (dot (d.a i) r)⁻¹ • r
  have hr₁ : r₁ ∈ pairOrthogonal (labelKernel d.a E) u v := Submodule.smul_mem _ _ hr
  have hir : dot (d.a i) r₁ = 1 := by
    rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hne]
  set h := u + v - (dot (d.a i) u + dot (d.a i) v) • r₁
  have hW : h ∈ labelKernel d.a E := (labelKernel d.a E).sub_mem
    ((labelKernel d.a E).add_mem sp.fr.hu sp.fr.hv)
    ((labelKernel d.a E).smul_mem _ (sp.fr.radical_le hr₁))
  have hai : dot (d.a i) h = 0 := by
    change dotLinear (d.a i) h = 0
    simp only [h, map_sub, map_add, map_smul]
    change dot (d.a i) u + dot (d.a i) v - _ * dot (d.a i) r₁ = 0
    rw [hir]; ring
  have hN : zornNorm h = 1 := by
    rw [sp.fr.norm_eq sp.sing hW]
    have hvu := sp.fr.vu
    simp only [h, zornPolar_sub_right, zornPolar_add_right, zornPolar_smul_right,
      zornPolar_self_eq_zero, sp.fr.huv, hvu]
    rw [zornPolar_symm v r₁, zornPolar_symm u r₁, sp.fr.rad r₁ hr₁ v sp.fr.hv,
      sp.fr.rad r₁ hr₁ u sp.fr.hu]
    ring
  refine ⟨h, ⟨hW, hai⟩, hN, ?_⟩
  rw [zornNorm_add, sp.sing x hxR, hN, sp.fr.rad x hxR h hW]; ring

/-- The compressed slice on the core labels, as a sum over core labels. -/
theorem proj_slice_sum {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) (t : Vec 8 F)
    (ht : t ∈ sp.U) :
    sp.proj (zorn w t) = ∑ s ∈ sp.core, (dot (d.a s) w * dot (d.b s) t) • d.c s := by
  rw [← sp.slice_eq hw ⟨t, ht⟩, sp.outMap_apply]
  exact Finset.sum_coe_sort sp.core (fun s => (dot (d.a s) w * dot (d.b s) t) • d.c s)

/-- **No coordinate axis, input side.** -/
theorem no_axis_input (hx : x ≠ 0) (i : Fin 18) (hi : i ∈ sp.core) (hix : dot (d.a i) x = 0)
    (y' : Vec 8 F) (hy'U : y' ∈ sp.U) (hy' : ∀ s ∈ sp.core, s ≠ i → dot (d.b s) y' = 0) :
    y' = 0 := by
  obtain ⟨h, ⟨hhW, hhi0⟩, hN, hNx⟩ := sp.regular_in_hyper hxR i hi
  have hhi : dot (d.a i) h = 0 := hhi0
  have hxW := sp.fr.radical_le hxR
  -- for `w` in the hyperplane, `y'` is a multiple of `L̄_w p`
  have hmult : ∀ w ∈ labelKernel d.a E, dot (d.a i) w = 0 → zornNorm w = 1 →
      y' = dot (zorn w y') z • zorn (zornConjugate w) (d.c e₂) := by
    intro w hw hwi hwN
    have hP := sp.proj_slice_sum hxR hw y' hy'U
    rw [Finset.sum_eq_zero (fun s hs => by
      by_cases hsi : s = i
      · rw [hsi, hwi, zero_mul, zero_smul]
      · rw [hy' s hs hsi, mul_zero, zero_smul])] at hP
    have hz : zorn w y' = dot (zorn w y') z • d.c e₂ := by
      have := hP; unfold proj at this; exact sub_eq_zero.mp this
    have := congrArg (zorn (zornConjugate w)) hz
    rw [zorn_conjugate_left, hwN, one_smul, zorn_smul_right] at this
    exact this
  have hxhW : x + h ∈ labelKernel d.a E := (labelKernel d.a E).add_mem hxW hhW
  have hxhi : dot (d.a i) (x + h) = 0 := by rw [fiveCircuit_dot_add_right, hix, hhi, add_zero]
  have e1 := hmult h hhW hhi hN
  have e2 := hmult (x + h) hxhW hxhi hNx
  set c₁ := dot (zorn h y') z
  set c₂ := dot (zorn (x + h) y') z
  have hsplit := conj_left_add_smul x h (d.c e₂) 1
  rw [one_smul, one_smul] at hsplit
  rw [hsplit] at e2
  -- compare the two expressions with `β_{e₂}`
  have hb : dot (d.b e₂) (zorn (zornConjugate h) (d.c e₂)) ≠ 0 := by
    have := sp.e2_identity hhW (d.c e₂)
    rw [hN, one_mul, sp.hz2] at this
    intro h0; rw [h0, mul_zero] at this; exact zero_ne_one this
  have key : c₂ • zorn (zornConjugate x) (d.c e₂) =
      (c₁ - c₂) • zorn (zornConjugate h) (d.c e₂) := by
    rw [sub_smul, ← e1]
    conv_rhs => rw [e2]
    rw [smul_add]; abel
  have hb2 := congrArg (dot (d.b e₂)) key
  rw [fiveCircuit_dot_smul_right, fiveCircuit_dot_smul_right, sp.e2_u0 hxR, mul_zero] at hb2
  have hc : c₁ = c₂ := by
    have := (mul_eq_zero.mp hb2.symm).resolve_right hb
    exact sub_eq_zero.mp this
  rw [hc, sub_self, zero_smul] at key
  have hc2 : c₂ = 0 := (smul_eq_zero.mp key).resolve_right (sp.u0_ne_zero hxR hx)
  rw [e1, hc, hc2, zero_smul]

/-- **No coordinate axis, output side.** -/
theorem no_axis_output (hx : x ≠ 0) (i : Fin 18) (hi : i ∈ sp.core) (hix : dot (d.a i) x = 0)
    (hφ : ∀ s ∈ sp.core, s ≠ i → dot (d.b e₁) (zorn (zornConjugate x) (d.c s)) = 0) : False := by
  obtain ⟨h, ⟨hhW, hhi0⟩, hN, _⟩ := sp.regular_in_hyper hxR i hi
  have hhi : dot (d.a i) h = 0 := hhi0
  set φL : Vec 8 F →ₗ[F] F := dotLinear (d.b e₁) ∘ₗ zornLeft (zornConjugate x)
  have hφL : ∀ t, φL t = dot (d.b e₁) (zorn (zornConjugate x) t) := fun t => rfl
  have hφp : φL (d.c e₂) = 0 := sp.lam_vanishes x hxR
  have hU : ∀ t ∈ sp.U, φL (zorn h t) = 0 := by
    intro t ht
    have hP := sp.proj_slice_sum hxR hhW t ht
    have hφP : φL (sp.proj (zorn h t)) = φL (zorn h t) := by
      unfold proj
      rw [map_sub, map_smul, hφp, smul_zero, sub_zero]
    rw [← hφP, hP, map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul]
    by_cases hsi : s = i
    · rw [hsi, hhi, zero_mul, zero_smul]
    · rw [hφL, hφ s hs hsi, smul_zero]
  have hall : ∀ t, φL (zorn h t) = dot (d.b e₁) t * φL (zorn h y) := by
    intro t
    have hmem : t - dot (d.b e₁) t • y ∈ sp.U := by
      rw [mem_U, show dot (d.b e₁) (t - dot (d.b e₁) t • y) =
        dot (d.b e₁) t - dot (d.b e₁) t * dot (d.b e₁) y by
          change dotLinear (d.b e₁) _ = _; rw [map_sub, map_smul]; rfl, sp.hy1]
      ring
    have := hU _ hmem
    rw [show zorn h (t - dot (d.b e₁) t • y) = zorn h t - dot (d.b e₁) t • zorn h y by
      change zornLeft h _ = _; rw [map_sub, map_smul]; rfl, map_sub, map_smul,
      smul_eq_mul] at this
    exact sub_eq_zero.mp this
  have hinv : ∀ t, φL t = dot (d.b e₁) (zorn (zornConjugate h) t) * φL (zorn h y) := by
    intro t
    rw [← hall, zorn_left_conjugate, hN, one_smul]
  have hc1 := hinv (d.c e₁)
  rw [hφL, sp.e1_phi hxR] at hc1
  have hq : dot (d.b e₁) (zorn (zornConjugate h) (d.c e₁)) ≠ 0 := by
    have := sp.e1_identity hhW
    rw [hN] at this
    intro h0; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hzero : φL (zorn h y) = 0 := (mul_eq_zero.mp hc1.symm).resolve_left hq
  obtain ⟨t, ht⟩ := sp.phi_ne_zero hxR hx
  rw [← hφL, hinv, hzero, mul_zero] at ht
  exact zero_ne_one ht

/-- `φ(A_w u₀) = 0` on `W`. -/
theorem phi_slice_u0 {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) :
    ∑ s ∈ sp.core, (dot (d.a s) w * dot (d.b s) (zorn (zornConjugate x) (d.c e₂))) *
      dot (d.b e₁) (zorn (zornConjugate x) (d.c s)) = 0 := by
  set φL : Vec 8 F →ₗ[F] F := dotLinear (d.b e₁) ∘ₗ zornLeft (zornConjugate x)
  have hφp : φL (d.c e₂) = 0 := sp.lam_vanishes x hxR
  have hu0U : zorn (zornConjugate x) (d.c e₂) ∈ sp.U := sp.lam_vanishes x hxR
  have hP := sp.proj_slice_sum hxR hw _ hu0U
  have h1 := congrArg φL hP
  rw [map_sum] at h1
  simp only [map_smul, smul_eq_mul] at h1
  show ∑ s ∈ sp.core, dot (d.a s) w * dot (d.b s) (zorn (zornConjugate x) (d.c e₂)) *
    φL (d.c s) = 0
  rw [← h1]
  unfold proj
  rw [map_sub, map_smul, hφp, smul_zero, sub_zero]
  change dot (d.b e₁) (zorn (zornConjugate x) (zorn w (zorn (zornConjugate x) (d.c e₂)))) = 0
  have e := zorn_polarized_composition x w (zorn (zornConjugate x) (d.c e₂))
  rw [zorn_left_conjugate, sp.sing x hxR, zero_smul, zorn_zero_right, add_zero,
    sp.fr.rad x hxR w hw, zero_smul] at e
  rw [e]
  simp [dot]

/-- **Choice of `j, k`.** -/
theorem exists_jk (h12 : ZornSingularThreeUsesTwelve F) (hx : x ≠ 0) (i : Fin 18)
    (hi : i ∈ sp.core) (hix : dot (d.a i) x = 0) :
    ∃ j ∈ sp.core, ∃ k ∈ sp.core, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      dot (d.b j) (zorn (zornConjugate x) (d.c e₂)) ≠ 0 ∧
      dot (d.b e₁) (zorn (zornConjugate x) (d.c k)) ≠ 0 := by
  have hu0U : zorn (zornConjugate x) (d.c e₂) ∈ sp.U := sp.lam_vanishes x hxR
  obtain ⟨j₀, hj₀, hj₀i, hj₀u⟩ : ∃ j ∈ sp.core, j ≠ i ∧
      dot (d.b j) (zorn (zornConjugate x) (d.c e₂)) ≠ 0 := by
    by_contra! h
    exact sp.u0_ne_zero hxR hx (sp.no_axis_input hxR hx i hi hix _ hu0U (fun s hs hsi => h s hs hsi))
  obtain ⟨k₀, hk₀, hk₀i, hk₀φ⟩ : ∃ k ∈ sp.core, k ≠ i ∧
      dot (d.b e₁) (zorn (zornConjugate x) (d.c k)) ≠ 0 := by
    by_contra! h
    exact sp.no_axis_output hxR hx i hi hix (fun s hs hsi => h s hs hsi)
  by_contra! hno
  have hjk : j₀ = k₀ := by
    by_contra hne; exact hk₀φ (hno j₀ hj₀ k₀ hk₀ hj₀i hk₀i hne hj₀u)
  subst hjk
  obtain ⟨w, ⟨hwW, hwi⟩, hwl⟩ := sp.other_nonzero_on_hyper h12 i j₀ hi hj₀ (Ne.symm hj₀i)
  have hsum := sp.phi_slice_u0 hxR hwW
  rw [Finset.sum_eq_single j₀] at hsum
  · exact mul_ne_zero (mul_ne_zero hwl hj₀u) hk₀φ hsum
  · intro s hs hsj
    by_cases hsi : s = i
    · rw [hsi]; change dot (d.a i) w = 0 at hwi; rw [hwi]; ring
    · by_cases hsu : dot (d.b s) (zorn (zornConjugate x) (d.c e₂)) = 0
      · rw [hsu]; ring
      · have : dot (d.b e₁) (zorn (zornConjugate x) (d.c j₀)) = 0 := by
          exact hno s hs j₀ hk₀ hsi hk₀i hsj hsu
        exact absurd this hk₀φ
  · intro h; exact absurd hj₀ h

end Root

end FiveSparse

end OctonionRank
