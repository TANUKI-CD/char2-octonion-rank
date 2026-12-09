import OctonionRank.LowerBound.FourCircuitGeometry

/-! Quadratic geometry of a five-dimensional input space `W` with a three-dimensional
subspace `R` polar-orthogonal to all of `W`. These are the annihilator and the polar duals of
the normals of a four-label circuit. The statements are about subspaces only. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2]

/-- A subspace of `W` whose span with `R` has dimension at most four is polar-zero. -/
theorem four_circuit_polar_zero_of_sup_le {W R K : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hR : finrank F R = 3)
    (hKW : K ≤ W) (hDim : finrank F ↥(K ⊔ R) ≤ 4) :
    ∀ x ∈ K, ∀ y ∈ K, zornPolar x y = 0 := by
  intro x hx y hy
  by_cases hxR : x ∈ R
  · exact hOrth x hxR y (hKW hy)
  · have hSup : R ⊔ Submodule.span F {x} ≤ K ⊔ R :=
      sup_le le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_sup_left hx)))
    have hEq : R ⊔ Submodule.span F {x} = K ⊔ R := by
      apply Submodule.eq_of_le_of_finrank_le hSup
      rw [Submodule.finrank_sup_span_singleton hxR]
      omega
    have hyM : y ∈ R ⊔ Submodule.span F {x} := hEq ▸ Submodule.mem_sup_left hy
    obtain ⟨r,hr,v,hv,rfl⟩ := Submodule.mem_sup.mp hyM
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_alternating,mul_zero,add_zero,
      zornPolar_symm]
    exact hOrth r hr x (hKW hx)

omit [CharP F 2] in
/-- A subspace of `W` spanning `W` together with `R` contains two vectors with nonzero polar
pairing. -/
theorem four_circuit_exists_polar_pair_of_sup {W R V : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hRW : R ≤ W)
    (hVW : V ≤ W) (hDim : 5 ≤ finrank F ↥(V ⊔ R)) :
    ∃ e ∈ V, ∃ f ∈ V, zornPolar e f ≠ 0 := by
  by_contra! h
  have hPZ : ∀ x ∈ V ⊔ R, ∀ y ∈ V ⊔ R, zornPolar x y = 0 := by
    intro x hx y hy
    obtain ⟨v,hv,r,hr,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v',hv',r',hr',rfl⟩ := Submodule.mem_sup.mp hy
    rw [zornPolar_add_left,zornPolar_add_right,zornPolar_add_right,h v hv v' hv',
      zornPolar_symm v r',hOrth r' hr' v (hVW hv),hOrth r hr v' (hVW hv'),
      hOrth r hr r' (hRW hr')]
    ring
  have := four_circuit_polar_zero_finrank_le_four hPZ
  omega

/-- Such a subspace contains a hyperbolic null pair. -/
theorem four_circuit_exists_null_pair_of_sup [IsAlgClosed F] {W R V : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hRW : R ≤ W)
    (hVW : V ≤ W) (hDim : 5 ≤ finrank F ↥(V ⊔ R)) :
    ∃ p ∈ V, ∃ q ∈ V, zornNorm p = 0 ∧ zornNorm q = 0 ∧ zornPolar p q = 1 := by
  obtain ⟨e,he,f,hf,hef⟩ := four_circuit_exists_polar_pair_of_sup hOrth hRW hVW hDim
  exact four_circuit_exists_null_pair he hf hef

omit [CharP F 2] in
/-- Such a subspace contains a nonnull vector. -/
theorem four_circuit_exists_nonnull_of_sup {W R V : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hRW : R ≤ W)
    (hVW : V ≤ W) (hDim : 5 ≤ finrank F ↥(V ⊔ R)) :
    ∃ w ∈ V, zornNorm w ≠ 0 := by
  obtain ⟨e,he,f,hf,hef⟩ := four_circuit_exists_polar_pair_of_sup hOrth hRW hVW hDim
  by_contra! h
  apply hef
  have hs := zornNorm_add e f
  rw [h e he,h f hf,h (e+f) (V.add_mem he hf)] at hs
  linear_combination -hs

/-- A subspace of the radical part together with a hyperbolic pair of `W` gains two
dimensions. -/
theorem four_circuit_sup_pair_finrank {W R P : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hPR : P ≤ R)
    {p q : Vec 8 F} (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q = 1) :
    finrank F ↥(P ⊔ Submodule.span F {p} ⊔ Submodule.span F {q}) = finrank F P + 2 := by
  have hpP : p ∉ P := by
    intro h
    rw [hOrth p (hPR h) q hq] at hpq
    exact zero_ne_one hpq
  have hqP : q ∉ P ⊔ Submodule.span F {p} := by
    intro h
    obtain ⟨r,hr,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_alternating,mul_zero,add_zero,
      zornPolar_symm,hOrth r (hPR hr) p hp] at hpq
    exact zero_ne_one hpq
  rw [Submodule.finrank_sup_span_singleton hqP,Submodule.finrank_sup_span_singleton hpP]

/-- A coordinate functional vanishing on such a radical part and a hyperbolic pair vanishes on
every subspace of the right dimension containing them. -/
theorem four_circuit_functional_vanishes_of_pair {W R P V : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hPR : P ≤ R)
    {p q : Vec 8 F} (hp : p ∈ W) (hq : q ∈ W) (hpq : zornPolar p q = 1)
    (hPV : P ≤ V) (hpV : p ∈ V) (hqV : q ∈ V) (hV : finrank F V ≤ finrank F P + 2)
    (g : Vec 8 F) (hgP : ∀ r ∈ P, dot g r = 0) (hgp : dot g p = 0) (hgq : dot g q = 0) :
    ∀ v ∈ V, dot g v = 0 := by
  have hLe : P ⊔ Submodule.span F {p} ⊔ Submodule.span F {q} ≤ V :=
    sup_le (sup_le hPV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpV)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqV))
  have hEq := Submodule.eq_of_le_of_finrank_le hLe
    (by rw [four_circuit_sup_pair_finrank hOrth hPR hp hq hpq]; exact hV)
  have hK : P ⊔ Submodule.span F {p} ⊔ Submodule.span F {q} ≤ LinearMap.ker (dotLinear g) := by
    refine sup_le (sup_le (fun r hr => hgP r hr) ?_) ?_
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgp)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgq)
  intro v hv
  exact hK (hEq ▸ hv)

/-- If `R` is totally singular, three null vectors of `W` cannot be pairwise non-orthogonal. -/
theorem four_circuit_three_nulls_some_orthogonal {W R : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hR : finrank F R = 3) (hRW : R ≤ W)
    (hW : finrank F W = 5) (hRnull : ∀ r ∈ R, zornNorm r = 0)
    {e₁ e₂ e₃ : Vec 8 F} (h₁ : e₁ ∈ W) (h₂ : e₂ ∈ W) (h₃ : e₃ ∈ W)
    (hn₁ : zornNorm e₁ = 0) (hn₂ : zornNorm e₂ = 0) (hn₃ : zornNorm e₃ = 0)
    (h₁₂ : zornPolar e₁ e₂ ≠ 0) (h₁₃ : zornPolar e₁ e₃ ≠ 0) (h₂₃ : zornPolar e₂ e₃ ≠ 0) :
    False := by
  have he₁R : e₁ ∉ R := fun h => h₁₂ (hOrth e₁ h e₂ h₂)
  have he₂R : e₂ ∉ R ⊔ Submodule.span F {e₁} := by
    intro h
    obtain ⟨r,hr,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply h₁₂
    rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_alternating,mul_zero,add_zero,
      zornPolar_symm,hOrth r hr e₁ h₁]
  have hLe : R ⊔ Submodule.span F {e₁} ⊔ Submodule.span F {e₂} ≤ W :=
    sup_le (sup_le hRW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₁)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₂))
  have hEq := Submodule.eq_of_le_of_finrank_le hLe (by
    rw [Submodule.finrank_sup_span_singleton he₂R,Submodule.finrank_sup_span_singleton he₁R]
    omega)
  have h₃' : e₃ ∈ R ⊔ Submodule.span F {e₁} ⊔ Submodule.span F {e₂} := hEq ▸ h₃
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h₃'
  obtain ⟨r,hr,v',hv',rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv'
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hr₁ := hOrth r hr e₁ h₁
  have hr₂ := hOrth r hr e₂ h₂
  have hN : zornNorm (r + a • e₁ + b • e₂) = a*b*zornPolar e₁ e₂ := by
    rw [zornNorm_add,zornNorm_add,zornNorm_smul,zornNorm_smul,hRnull r hr,hn₁,hn₂,
      zornPolar_add_left]
    simp only [zornPolar_smul_left,zornPolar_smul_right,hr₁,hr₂]
    ring
  rw [hN] at hn₃
  have hP₁ : zornPolar e₁ (r + a • e₁ + b • e₂) = b * zornPolar e₁ e₂ := by
    rw [zornPolar_add_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_alternating,zornPolar_symm e₁ r,hr₁]
    ring
  have hP₂ : zornPolar e₂ (r + a • e₁ + b • e₂) = a * zornPolar e₁ e₂ := by
    rw [zornPolar_add_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_alternating,zornPolar_symm e₂ r,hr₂,zornPolar_symm e₂ e₁]
    ring
  rcases mul_eq_zero.mp hn₃ with hab | hP
  · rcases mul_eq_zero.mp hab with ha | hb
    · rw [hP₂,ha,zero_mul] at h₂₃
      exact h₂₃ rfl
    · rw [hP₁,hb,zero_mul] at h₁₃
      exact h₁₃ rfl
  · exact h₁₂ hP

/-- If `R` is not totally singular, its null vectors form a two-dimensional subspace. -/
theorem four_circuit_null_radical_exists [IsAlgClosed F] {W R : Submodule F (Vec 8 F)}
    (hOrth : ∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0) (hR : finrank F R = 3) (hRW : R ≤ W)
    {c₀ : Vec 8 F} (hc₀ : c₀ ∈ R) (hc₀N : zornNorm c₀ ≠ 0) :
    ∃ R₀ : Submodule F (Vec 8 F), R₀ ≤ R ∧ finrank F R₀ = 2 ∧
      ∀ r, r ∈ R₀ ↔ r ∈ R ∧ zornNorm r = 0 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hPZ (x y : Vec 8 F) (hx : x ∈ R) (hy : y ∈ R) : zornPolar x y = 0 := hOrth x hx y (hRW hy)
  let R₀ : Submodule F (Vec 8 F) :=
    { carrier := {r | r ∈ R ∧ zornNorm r = 0}
      add_mem' := by
        rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
        refine ⟨R.add_mem hx hy,?_⟩
        rw [zornNorm_add,hx0,hy0,hPZ x y hx hy]
        ring
      zero_mem' := ⟨R.zero_mem,by simp [zornNorm]⟩
      smul_mem' := by
        rintro c x ⟨hx,hx0⟩
        exact ⟨R.smul_mem c hx,by rw [zornNorm_smul,hx0,mul_zero]⟩ }
  have hMem (r : Vec 8 F) : r ∈ R₀ ↔ r ∈ R ∧ zornNorm r = 0 := Iff.rfl
  have hLe : R₀ ≤ R := fun r hr => ((hMem r).mp hr).1
  have hc₀R₀ : c₀ ∉ R₀ := fun h => hc₀N ((hMem c₀).mp h).2
  have hUp : R ≤ R₀ ⊔ Submodule.span F {c₀} := by
    intro r hr
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (zornNorm r / zornNorm c₀) (n := 2) (by decide)
    have hrs : r + s • c₀ ∈ R₀ := by
      refine (hMem _).mpr ⟨R.add_mem hr (R.smul_mem s hc₀),?_⟩
      rw [zornNorm_add,zornNorm_smul,hs,div_mul_cancel₀ _ hc₀N,zornPolar_smul_right,
        hPZ r c₀ hr hc₀]
      linear_combination zornNorm r * hTwo
    have he : r = (r + s • c₀) + (-s) • c₀ := by rw [neg_smul]; abel
    rw [he]
    exact Submodule.add_mem_sup hrs (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c₀))
  have h₁ := Submodule.finrank_mono hUp
  rw [Submodule.finrank_sup_span_singleton hc₀R₀] at h₁
  have h₂ : finrank F R₀ < finrank F R := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hLe (fun he => hc₀R₀ (he ▸ hc₀)))
  exact ⟨R₀,hLe,by omega,hMem⟩

omit [CharP F 2] in
/-- At a nonnull first input, the opposing coefficients on any superset of its active labels
have trivial annihilators. -/
theorem four_circuit_nonnull_opposing_kernels_trivial {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {w : Vec 8 F} (hw : zornNorm w ≠ 0)
    (M : Finset (Fin r)) (hM : activeLabels d w ⊆ M) :
    (∀ y ∈ labelKernel d.b M, y = 0) ∧ (∀ z ∈ labelKernel d.c M, z = 0) := by
  have hTerm (y : Vec 8 F) : zorn w y = ∑ t, (dot (d.a t) w * dot (d.b t) y) • d.c t := by
    rw [← eval_zornTensor,d.eval_eq]
    funext o
    simp [Finset.sum_apply,smul_eq_mul]
  have hVanish (t : Fin r) (ht : t ∉ M) : dot (d.a t) w = 0 := by
    by_contra hn
    exact ht (hM ((mem_activeLabels _ _ _).mpr hn))
  refine ⟨fun y hy => ?_,fun z hz => ?_⟩
  · have h0 : zorn w y = 0 := by
      rw [hTerm]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ M
      · rw [(mem_labelKernel _ _ _).mp hy t ht,mul_zero,zero_smul]
      · rw [hVanish t ht,zero_mul,zero_smul]
    have h := zorn_conjugate_left w y
    rw [h0,zorn_zero_right] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hw
  · have hComm (a x : Vec 8 F) : dot a x = dot x a := by
      simp only [dot,mul_comm]
    have hz0 (v : Vec 8 F) : dot v z = 0 := by
      obtain ⟨y,rfl⟩ : ∃ y, zorn w y = v :=
        ⟨(zornNorm w)⁻¹ • zorn (zornConjugate w) v,by
          rw [zorn_smul_right,zorn_left_conjugate,smul_smul,inv_mul_cancel₀ hw,one_smul]⟩
      rw [hTerm,hComm _ z]
      change dotLinear z _ = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro t _
      rw [map_smul]
      by_cases ht : t ∈ M
      · change _ • dot z (d.c t) = 0
        rw [hComm z (d.c t),(mem_labelKernel _ _ _).mp hz t ht,smul_zero]
      · rw [hVanish t ht,zero_mul,zero_smul]
    funext i
    have h := hz0 (Pi.single i 1)
    simpa [dot,Pi.single_apply] using h

end OctonionRank
