import OctonionRank.LowerBound.PairedQuadricSmoothCoreScalar
import OctonionRank.LowerBound.SmoothDiagUnitSetup
import Mathlib.Tactic.ComputeDegree

/-! Exclusion of the unit diagonal twist (`smooth_polar_pair_exclusion`, section "The unit
multiplier", semisimple case). With `G = 1` and `H = diag(t, t')`, `t t' = 1`, `t ≠ t'`, the
twist `W u = uᵀ H + u` has rank three with left kernel `ν u = t u₀₁ + u₁₀`. The identity
`Θ = 0` gives `ν D = ε ν`; the nodes with `z ≠ ε` lie in `ker ν` (at most three), and the
remaining at least seven nodes are rank-one kernel points of the `3 × 4` pencil
`D + ε - r W` mapping into `ker ν`. Its Cramer curve meets the rank-one locus in at most six
points. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

/-- The unit diagonal twist is impossible. -/
theorem SmoothPairCore.false_of_diag_unit [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F)
    (hG : K.G = 1) (t t' : F) (htt : t ≠ t') (h1 : t * t' = 1)
    (hH : K.H = !![t, 0; 0, t']) : False := by
  classical
  have ht1 : t + 1 ≠ 0 := by
    intro h; apply htt
    have : t = 1 := by linear_combination (norm := char2_ring) h
    subst this; linear_combination -h1
  have ht1' : t' + 1 ≠ 0 := by
    intro h; apply htt
    have : t' = 1 := by linear_combination (norm := char2_ring) h
    subst this; linear_combination h1
  have ht' : t' ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  -- the twist `W`
  let Wl : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
    { toFun := fun u => uᵀ * K.H + (1 : F) • u
      map_add' := fun u v => by
        rw [Matrix.transpose_add, Matrix.add_mul, smul_add]; abel
      map_smul' := fun a u => by
        rw [Matrix.transpose_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_comm] }
  have W00 : ∀ u, Wl u 0 0 = (t + 1) * u 0 0 := by
    intro u; simp [Wl, hH, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have W01 : ∀ u, Wl u 0 1 = u 0 1 + t' * u 1 0 := by
    intro u; simp [Wl, hH, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have W10 : ∀ u, Wl u 1 0 = t * u 0 1 + u 1 0 := by
    intro u; simp [Wl, hH, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have W11 : ∀ u, Wl u 1 1 = (t' + 1) * u 1 1 := by
    intro u; simp [Wl, hH, Matrix.mul_apply, Fin.sum_univ_two]; ring
  -- the left kernel `ν` and the identity `ν D = ε ν`
  let ν : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := t • entry2 0 1 + entry2 1 0
  have hνa : ∀ u, ν u = t * u 0 1 + u 1 0 := fun u => by simp [ν]
  have hνW : ∀ u, ν (Wl u) = 0 := by
    intro u; rw [hνa, W01, W10]
    linear_combination (norm := char2_ring) u 1 0 * h1
  have hσ : (1 : F) ^ 2 = K.H.det := by
    rw [hH, Matrix.det_fin_two_of]; linear_combination -h1
  have hth := K.theta hG 1 hσ ν (entry2 1 0) (fun u => hνW u)
    (fun u => by show (Wl u) 1 0 = ν u; rw [W10, hνa])
  obtain ⟨ε, hε2, hε⟩ : ∃ ε : F, ε * ε = ε ∧ ∀ u, ν (K.D u) = ε * ν u := by
    rcases bilin_prod_zero (ν ∘ₗ K.D) (ν ∘ₗ K.D + ν) (fun u hu => by
      have := hth u hu
      simp only [LinearMap.comp_apply, LinearMap.add_apply]
      linear_combination (norm := char2_ring) this) with h | h
    · exact ⟨0, by ring, fun u => by
        have := LinearMap.congr_fun h u; simpa using this⟩
    · refine ⟨1, by ring, fun u => ?_⟩
      have := LinearMap.congr_fun h u
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
      linear_combination (norm := char2_ring) this
  -- the parameter `z = r' + r ∈ {0, 1}`
  set z : Fin 10 → F := fun τ => K.r' τ + K.r τ with hz
  have hD : ∀ τ, K.D (K.N.u τ) = z τ • K.N.u τ + K.r τ • Wl (K.N.u τ) := by
    intro τ; have := K.eigen_W hG 1 τ; rw [one_mul] at this; exact this
  have hνz : ∀ τ, (z τ + ε) * ν (K.N.u τ) = 0 := by
    intro τ
    have e := hε (K.N.u τ)
    rw [hD τ, map_add, map_smul, map_smul, hνW, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero] at e
    linear_combination (norm := char2_ring) e
  -- the nodes with `z ≠ ε` lie in `ker ν`
  have hkν : finrank F (LinearMap.ker ν) ≤ 3 := by
    by_contra hc
    have hM : finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by simp [Module.finrank_matrix]
    have htop : LinearMap.ker ν = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by rw [hM]; omega))
    have h0 : e2 1 0 ∈ LinearMap.ker ν := by rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker, hνa] at h0
    simp [e2] at h0
  let Bs : Finset (Fin 10) := Finset.univ.filter (fun τ => z τ ≠ ε)
  let Ss : Finset (Fin 10) := Finset.univ.filter (fun τ => z τ = ε)
  have hBν : ∀ τ ∈ Bs, ν (K.N.u τ) = 0 := by
    intro τ hτ
    have hne : z τ ≠ ε := (Finset.mem_filter.mp hτ).2
    have hne' : z τ + ε ≠ 0 := by
      intro h0; apply hne; linear_combination (norm := char2_ring) h0
    exact (mul_eq_zero.mp (hνz τ)).resolve_left hne'
  have hBc : Bs.card ≤ 3 :=
    K.N.card_le_of_mem_subspace (LinearMap.ker ν) 3 hkν (by norm_num) Bs hBν
  have hSc : 7 ≤ Ss.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun τ : Fin 10 => z τ = ε)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change Ss.card + Bs.card = 10 at this
    omega
  -- on the remaining nodes `(D + ε) u = r W u`
  let M : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F := K.D + ε • LinearMap.id
  have hMS : ∀ τ ∈ Ss, M (K.N.u τ) = K.r τ • Wl (K.N.u τ) := by
    intro τ hτ
    have hzτ : z τ = ε := (Finset.mem_filter.mp hτ).2
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hD τ, hzτ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    char2_ring
  -- the Moebius parameter `s = 1 / (r - c)`
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image K.r)
  have hrc : ∀ τ, K.r τ - c ≠ 0 := by
    intro τ h0; apply hc; rw [sub_eq_zero] at h0; rw [← h0]; simp
  let s : Fin 10 → F := fun τ => (K.r τ - c)⁻¹
  -- the pencil `s (M - c W) - W` on the coordinates `00, 01, 11`
  let lam : Fin 3 → (Matrix (Fin 2) (Fin 2) F →ₗ[F] F) := ![entry2 0 0, entry2 0 1, entry2 1 1]
  let ρ : Fin 3 → (Matrix (Fin 2) (Fin 2) F →ₗ[F] F) := fun i => lam i ∘ₗ (M - c • Wl)
  let ω : Fin 3 → (Matrix (Fin 2) (Fin 2) F →ₗ[F] F) := fun i => lam i ∘ₗ Wl
  let P : Fin 3 → Fin 4 → F[X] := fun i k => C (coeffs4 (ρ i) k) * X - C (coeffs4 (ω i) k)
  have hPdeg : ∀ i k, (P i k).natDegree ≤ 1 := by
    intro i k; simp only [P]; compute_degree!
  have hPev : ∀ w i, (fun k => Polynomial.eval w (P i k)) = w • coeffs4 (ρ i) - coeffs4 (ω i) := by
    intro w i; funext k; simp [P]; ring
  have hPdot : ∀ w i u, (fun k => Polynomial.eval w (P i k)) ⬝ᵥ vec4 u = w * ρ i u - ω i u := by
    intro w i u
    rw [hPev, sub_dotProduct, smul_dotProduct, coeffs4_dot, coeffs4_dot, smul_eq_mul]
  have hρS : ∀ τ ∈ Ss, ∀ i, ρ i (K.N.u τ) = (K.r τ - c) * ω i (K.N.u τ) := by
    intro τ hτ i
    simp only [ρ, ω, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, hMS τ hτ,
      ← sub_smul, map_smul, smul_eq_mul]
  -- the pencil never vanishes
  have hnz : ∀ w, ∃ i k, Polynomial.eval w (P i k) ≠ 0 := by
    intro w
    by_contra hcon
    push Not at hcon
    have hzero : ∀ i u, w * ρ i u - ω i u = 0 := by
      intro i u
      rw [← hPdot]
      have : (fun k => Polynomial.eval w (P i k)) = 0 := funext fun k => hcon i k
      rw [this, zero_dotProduct]
    by_cases hw : w = 0
    · have := hzero 0 (e2 0 0)
      simp only [hw, zero_mul, zero_sub, neg_eq_zero, ω, lam, LinearMap.comp_apply] at this
      change Wl (e2 0 0) 0 0 = 0 at this
      rw [W00] at this
      simp [e2] at this
      exact ht1 this
    have hconst : ∀ τ ∈ Ss, w * (K.r τ - c) = 1 := by
      intro τ hτ
      by_contra hne
      have hne' : w * (K.r τ - c) - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hω : ∀ i, ω i (K.N.u τ) = 0 := by
        intro i
        have e := hzero i (K.N.u τ)
        rw [hρS τ hτ i] at e
        have : (w * (K.r τ - c) - 1) * ω i (K.N.u τ) = 0 := by linear_combination e
        exact (mul_eq_zero.mp this).resolve_left hne'
      have e0 := hω 0; have e1 := hω 1; have e2' := hω 2
      simp only [ω, lam, LinearMap.comp_apply] at e0 e1 e2'
      change Wl (K.N.u τ) 0 0 = 0 at e0
      change Wl (K.N.u τ) 0 1 = 0 at e1
      change Wl (K.N.u τ) 1 1 = 0 at e2'
      rw [W00] at e0; rw [W01] at e1; rw [W11] at e2'
      have a0 : K.N.u τ 0 0 = 0 := (mul_eq_zero.mp e0).resolve_left ht1
      have a3 : K.N.u τ 1 1 = 0 := (mul_eq_zero.mp e2').resolve_left ht1'
      have a1 : K.N.u τ 0 1 = t' * K.N.u τ 1 0 := by linear_combination (norm := char2_ring) e1
      have hd := K.N.det_zero τ
      rw [Matrix.det_fin_two, a0, a3, a1] at hd
      have a2 : K.N.u τ 1 0 = 0 := by
        have : t' * K.N.u τ 1 0 ^ 2 = 0 := by linear_combination -hd
        exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left ht')
      apply K.N.u_ne τ
      ext i j; fin_cases i <;> fin_cases j <;> simp [a0, a1, a2, a3]
    -- all remaining nodes share `r = c + 1 / w`: contradiction with the spread condition
    obtain ⟨cc, hc1, hc2⟩ := K.spread (e2 1 0)
    have hterm : ∀ τ, cc τ * K.r τ * ν (K.N.u τ) = (c + w⁻¹) * (cc τ * ν (K.N.u τ)) := by
      intro τ
      by_cases hτ : τ ∈ Ss
      · have := hconst τ hτ
        have hr : K.r τ = c + w⁻¹ := by
          field_simp; linear_combination this
        rw [hr]; ring
      · have hτB : τ ∈ Bs := by simpa [Bs, Ss] using hτ
        rw [hBν τ hτB]; ring
    have := congrArg ν hc2
    rw [map_sum] at this
    simp only [map_smul, smul_eq_mul, hterm] at this
    rw [← Finset.mul_sum] at this
    have h0 : ∑ τ, cc τ * ν (K.N.u τ) = 0 := by
      have := congrArg ν hc1
      rw [map_sum, map_zero] at this
      simpa only [map_smul, smul_eq_mul] using this
    rw [h0, mul_zero, hνa] at this
    simp [e2] at this
  -- the Cramer polynomial is nonzero
  have hf : cramerRank P ≠ 0 := by
    intro h0
    have h := congrArg (Polynomial.eval 0) h0
    have hR : (fun i k => Polynomial.eval 0 (P i k)) = twistRows t t' := by
      funext i k
      have := congrFun (hPev 0 i) k
      rw [this]
      fin_cases i <;> fin_cases k <;>
        simp [coeffs4, ω, lam, twistRows, e2, W00, W01, W11] <;> char2_ring
    simp only [cramerRank, eval_sub, eval_mul, eval_cramerDet, hR, eval_zero] at h
    rw [twist_cramer_value] at h
    have : (t + 1) ^ 2 * (t' + 1) ^ 2 * t' ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht1) (pow_ne_zero _ ht1')) ht'
    exact this h
  -- the count
  let e : Fin Ss.card ≃ Ss := Ss.equivFin.symm
  let x : Fin Ss.card → Fin 4 → F := fun i => vec4 (K.N.u (e i))
  let sv : Fin Ss.card → F := fun i => s (e i)
  have hk : ∀ i j, (fun k => Polynomial.eval (sv i) (P j k)) ⬝ᵥ x i = 0 := by
    intro i j
    simp only [x, sv]
    rw [hPdot, hρS _ (e i).2 j, ← mul_assoc, inv_mul_cancel₀ (hrc _), one_mul, sub_self]
  have hd : ∀ i, x i 0 * x i 3 = x i 1 * x i 2 := by
    intro i
    have := K.N.det_zero (e i)
    rw [Matrix.det_fin_two] at this
    simp only [x, vec4, LinearMap.coe_mk, AddHom.coe_mk]
    simp
    linear_combination this
  have hind : ∀ T : Finset (Fin Ss.card), T.card ≤ 4 →
      LinearIndependent F (fun i : T => x i) := by
    intro T hT
    let emb : Fin Ss.card ↪ Fin 10 := e.toEmbedding.trans (Function.Embedding.subtype _)
    let S' : Finset (Fin 10) := T.map emb
    have hS' : S'.card ≤ 4 := by simpa [S'] using hT
    have hli := (K.N.li_of_card S' hS').map' vec4 (LinearMap.ker_eq_bot.mpr vec4_injective)
    let φ : T → S' := fun i => ⟨emb i, Finset.mem_map_of_mem _ i.2⟩
    have hφ : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      have h := congrArg (fun p : S' => (p : Fin 10)) hab
      exact emb.injective h
    exact hli.comp φ hφ
  have := card_le_six_of_pencil P hPdeg hf x sv hk hd hind hnz
  omega

end OctonionRank
