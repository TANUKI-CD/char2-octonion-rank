import OctonionRank.LowerBound.PrimitiveCopyObstruction

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem spin_basis_scaling_square_kernel (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ v : Vec 4 F)
    (h : spinBasisScaling e δ (spinBasisScaling e δ v) = 0) :
    spinBasisScaling e δ v = 0 := by
  apply e.symm.injective
  rw [map_zero]
  funext i
  have he := congrArg (fun w => e.symm w i) h
  rw [spin_basis_scaling_coordinate,spin_basis_scaling_coordinate,map_zero] at he
  change δ i * (δ i * e.symm v i) = 0 at he
  rw [spin_basis_scaling_coordinate]
  rcases mul_eq_zero.mp he with hδ | he
  · rw [hδ,zero_mul]
    rfl
  · exact he

theorem square_zero_rank_two_no_rank_one_diagonal_lift
    (N : Vec 4 F →ₗ[F] Vec 4 F) (hN : ∀ v, N (N v) = 0) (hRank : finrank F N.range = 2)
    (φ : Dual F (Vec 4 F)) (u : Vec 4 F)
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ : Vec 4 F)
    (h : N + φ.smulRight u = spinBasisScaling e δ) : False := by
  let D := spinBasisScaling e δ
  let K := φ.ker ⊓ (φ.comp N).ker
  have h4 : finrank F (Vec 4 F) = 4 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hKer : finrank F N.ker = 2 := by
    have he := N.finrank_range_add_finrank_ker
    omega
  have hK3 (ψ : Dual F (Vec 4 F)) : 3 ≤ finrank F ψ.ker := by
    have hD := ψ.finrank_range_add_finrank_ker
    have hR : finrank F ψ.range ≤ 1 := (Submodule.finrank_le _).trans_eq (finrank_self F)
    omega
  have hK : 2 ≤ finrank F K := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq φ.ker (φ.comp N).ker
    have hh : finrank F ↥(φ.ker ⊔ (φ.comp N).ker) ≤ 4 := (Submodule.finrank_le _).trans_eq h4
    have h1 := hK3 φ
    have h2 := hK3 (φ.comp N)
    change 2 ≤ finrank F ↥(φ.ker ⊓ (φ.comp N).ker)
    omega
  have hNK : K ≤ N.ker := by
    intro v hv
    have hDv : D v = N v := by
      change spinBasisScaling e δ v = _
      rw [← h]
      change N v + φ v • u = N v
      rw [(show φ v = 0 from hv.1),zero_smul,add_zero]
    have hDDv : D (D v) = 0 := by
      change spinBasisScaling e δ (D v) = 0
      rw [hDv,← h]
      change N (N v) + φ (N v) • u = 0
      rw [hN,(show φ (N v) = 0 from hv.2),zero_smul,add_zero]
    change N v = 0
    rw [← hDv]
    exact spin_basis_scaling_square_kernel e δ v hDDv
  have hEq : K = N.ker := Submodule.eq_of_le_of_finrank_le hNK (hKer ▸ hK)
  have hR : N.range ≤ N.ker := by
    rintro _ ⟨v,rfl⟩
    exact hN v
  have hφ (v : Vec 4 F) : φ (N v) = 0 := by
    have hv : N v ∈ K := hEq.symm ▸ hR ⟨v,rfl⟩
    exact hv.1
  have hSub : φ.ker ≤ K := fun v hv => ⟨hv,hφ v⟩
  have h := Submodule.finrank_mono hSub
  rw [hEq,hKer] at h
  have h' := hK3 φ
  omega

theorem nonzero_alternating_square_zero_copy_operator_rank_two [CharP F 2]
    (N : Vec 4 F →ₗ[F] Vec 4 F)
    (hAlt : ∀ v, standardSpinCopyForm v (N v) = 0) (hSq : ∀ v, N (N v) = 0)
    (hN : N ≠ 0) : finrank F N.range = 2 := by
  have h4 : finrank F (Vec 4 F) = 4 := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hR : N.range ≤ N.ker := by
    rintro _ ⟨v,rfl⟩
    exact hSq v
  have hRank := N.finrank_range_add_finrank_ker
  have hUpper := Submodule.finrank_mono hR
  obtain ⟨u,hu⟩ : ∃ u, N u ≠ 0 := by
    by_contra! hn
    exact hN (LinearMap.ext hn)
  obtain ⟨v,hv⟩ : ∃ v, standardSpinCopyForm v (N u) ≠ 0 := by
    by_contra! hn
    exact hu (standard_spin_copy_form_nondegenerate _ hn)
  have hv' : standardSpinCopyForm u (N v) ≠ 0 := by
    rw [alternating_copy_operator_self_adjoint standardSpinCopyForm standard_spin_copy_form_symm N hAlt,
      standard_spin_copy_form_symm (N u) v]
    exact hv
  have hPair : N v ∉ Submodule.span F {N u} := by
    intro h
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    apply hv'
    rw [← hs,map_smul,hAlt,smul_zero]
  have hSub : Submodule.span F {N u} ⊔ Submodule.span F {N v} ≤ N.range := by
    apply sup_le <;> apply Submodule.span_le.mpr <;> rw [Set.singleton_subset_iff] <;> exact ⟨_,rfl⟩
  have hLower := Submodule.finrank_mono hSub
  rw [Submodule.finrank_sup_span_singleton hPair,finrank_span_singleton hu] at hLower
  omega

theorem primitive_spin_operator_scalar_of_rank_one_diagonal_lift [CharP F 2] [IsAlgClosed F]
    (x : Vec 8 F) (hTau : x 1 + x 4 = 0)
    (φ : Dual F (Vec 4 F)) (u : Vec 4 F)
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ : Vec 4 F)
    (h : standardSpinCopyOperator x + φ.smulRight u = spinBasisScaling e δ) :
    ∃ s : F, standardSpinCopyOperator x = s • LinearMap.id := by
  let A := standardSpinCopyOperator x
  let n := x 1 * x 4 + x 2 * x 5 + x 3 * x 6
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq n zero_lt_two
  refine ⟨s,?_⟩
  by_contra hne
  let N := A - s • LinearMap.id
  have hN : N ≠ 0 := sub_ne_zero.mpr hne
  have hAlt (v : Vec 4 F) : standardSpinCopyForm v (N v) = 0 := by
    change standardSpinCopyForm v (A v - s • v) = 0
    rw [map_sub,map_smul,standard_spin_copy_form_alternating,smul_zero,sub_zero]
    exact standard_spin_copy_operator_alternating x v
  have hSquare (v : Vec 4 F) : A (A v) = n • v := by
    change standardSpinCopyOperator x (standardSpinCopyOperator x v) = _
    rw [standard_spin_copy_operator_square,hTau,zero_smul,zero_add]
  have hSq (v : Vec 4 F) : N (N v) = 0 := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hDouble (v : Vec 4 F) : v + v = 0 := by rw [← two_smul F,hTwo,zero_smul]
    change A (A v - s • v) - s • (A v - s • v) = 0
    rw [map_sub,map_smul,smul_sub,smul_smul,← pow_two,hs,hSquare]
    calc n • v - s • A v - (s • A v - n • v) = n • v + n • v - (s • A v + s • A v) := by abel
      _ = 0 := by rw [hDouble,hDouble,sub_zero]
  have hRank := nonzero_alternating_square_zero_copy_operator_rank_two N hAlt hSq hN
  apply square_zero_rank_two_no_rank_one_diagonal_lift N hSq hRank φ u e (fun i => δ i - s)
  have he : spinBasisScaling e δ - s • LinearMap.id = spinBasisScaling e (fun i => δ i - s) := by
    apply LinearMap.ext
    intro v
    apply e.symm.injective
    funext i
    change e.symm (spinBasisScaling e δ v - s • v) i = e.symm (spinBasisScaling e _ v) i
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,spin_basis_scaling_coordinate,spin_basis_scaling_coordinate]
    exact (sub_mul _ _ _).symm
  rw [← he,← h]
  change (A - s • LinearMap.id) + φ.smulRight u = (A + φ.smulRight u) - s • LinearMap.id
  abel

end OctonionRank
