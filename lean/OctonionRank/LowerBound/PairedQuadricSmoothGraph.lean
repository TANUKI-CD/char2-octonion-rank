import OctonionRank.LowerBound.PairedQuadricSmoothNodes

/-! In a chart, the ten nodes of a smooth side lie on the graph of the `(3,1)` equation:
the two cubic coefficients are coprime and the nodes have distinct first affine coordinates,
so every node is a multiple of the quartic curve `x ↦ (1,x)ᵀ (Φ₁(x), Φ₀(x))`. -/

namespace OctonionRank

open Module Matrix Polynomial Finset Classical

variable {F : Type*} [Field F]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Nodes in a subspace of small dimension contradict independence. -/
theorem false_of_mem_subspace (K : Submodule F (Matrix (Fin 2) (Fin 2) F)) (S : Finset (Fin 10))
    (hS : ∀ t ∈ S, N.u t ∈ K) (hlt : finrank F K < S.card) (hS4 : S.card ≤ 4) : False := by
  classical
  let g : S → K := fun t => ⟨N.u t, hS t t.2⟩
  have hnot : ¬ LinearIndependent F g := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let c' : Fin 10 → F := fun t => if h : t ∈ S then c ⟨t, h⟩ else 0
  have hsum : ∑ t ∈ S, c' t • N.u t = 0 := by
    have := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, g, Submodule.coe_zero] at this
    rw [← this, ← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro t _
    simp [c', t.2]
  have := N.indep S hS4 c' hsum i i.2
  simp [c'] at this
  exact hi this

/-- At most `m` nodes in a subspace of dimension `m < 4`. -/
theorem card_le_of_mem_subspace (K : Submodule F (Matrix (Fin 2) (Fin 2) F)) (m : ℕ)
    (hK : finrank F K ≤ m) (hm : m < 4) (S : Finset (Fin 10)) (hS : ∀ t ∈ S, N.u t ∈ K) :
    S.card ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ S.card by omega)
  exact N.false_of_mem_subspace K T (fun t ht => hS t (hT ht)) (by omega) (by omega)

/-- The affine coordinates of a node in the chart. -/
noncomputable def nx (t : Fin 10) : F := N.u t 1 0 / N.u t 0 0
noncomputable def ny (t : Fin 10) : F := N.u t 0 1 / N.u t 0 0

theorem u_eq (hc : N.IsChart) (t : Fin 10) :
    N.u t = N.u t 0 0 • !![1, N.ny t; N.nx t, N.nx t * N.ny t] := by
  have h0 := hc.corner t
  have hd := N.det_zero t
  rw [Matrix.det_fin_two] at hd
  ext i j; fin_cases i <;> fin_cases j <;> simp [nx, ny] <;> field_simp
  linear_combination hd

theorem node_f [CharP F 2] (hc : N.IsChart) (t : Fin 10) :
    (N.phi 0).eval (N.nx t) + N.ny t * (N.phi 1).eval (N.nx t) = 0 := by
  have hu := N.u_eq hc t
  have hv : Matrix.vecMul ![N.nx t, 1] (N.u t) = 0 := by
    rw [hu]; funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;> char2_ring
  have key := N.splitP t _ hv
  rw [hu, map_smul] at key
  have e : (!![1, N.ny t; N.nx t, N.nx t * N.ny t] : Matrix (Fin 2) (Fin 2) F) =
      (e2 0 0 + N.nx t • e2 1 0) + N.ny t • (e2 0 1 + N.nx t • e2 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [e, map_add, map_smul] at key
  rw [phi_eval, phi_eval]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at key
  have h0 := hc.corner t
  have : N.u t 0 0 * ((N.nx t) ^ 2 * N.LP (e2 0 0 + N.nx t • e2 1 0) 0 +
      N.LP (e2 0 0 + N.nx t • e2 1 0) 1 + N.ny t * ((N.nx t) ^ 2 *
        N.LP (e2 0 1 + N.nx t • e2 1 1) 0 + N.LP (e2 0 1 + N.nx t • e2 1 1) 1)) = 0 := by
    linear_combination key
  exact (mul_eq_zero.mp this).resolve_left h0

theorem node_g [CharP F 2] (hc : N.IsChart) (t : Fin 10) :
    (N.psi 0).eval (N.ny t) + N.nx t * (N.psi 1).eval (N.ny t) = 0 := by
  have hu := N.u_eq hc t
  have hw : (N.u t).mulVec ![N.ny t, 1] = 0 := by
    rw [hu]; funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct] <;> char2_ring
  have key := N.splitQ t _ hw
  rw [hu, map_smul] at key
  have e : (!![1, N.ny t; N.nx t, N.nx t * N.ny t] : Matrix (Fin 2) (Fin 2) F) =
      (e2 0 0 + N.ny t • e2 0 1) + N.nx t • (e2 1 0 + N.ny t • e2 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [e, map_add, map_smul] at key
  rw [psi_eval, psi_eval]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at key
  have h0 := hc.corner t
  have : N.u t 0 0 * ((N.ny t) ^ 2 * N.LQ (e2 0 0 + N.ny t • e2 0 1) 0 +
      N.LQ (e2 0 0 + N.ny t • e2 0 1) 1 + N.nx t * ((N.ny t) ^ 2 *
        N.LQ (e2 1 0 + N.ny t • e2 1 1) 0 + N.LQ (e2 1 0 + N.ny t • e2 1 1) 1)) = 0 := by
    linear_combination key
  exact (mul_eq_zero.mp this).resolve_left h0

theorem node_dist (hc : N.IsChart) (t s : Fin 10) (hx : N.nx t = N.nx s) (hy : N.ny t = N.ny s) :
    t = s := by
  by_contra hts
  let c : Fin 10 → F := fun r => if r = t then N.u s 0 0 else -N.u t 0 0
  have ct : c t = N.u s 0 0 := by simp [c]
  have cs : c s = -N.u t 0 0 := by simp [c, Ne.symm hts]
  have hsum : ∑ r ∈ ({t, s} : Finset (Fin 10)), c r • N.u r = 0 := by
    rw [Finset.sum_pair hts, ct, cs]
    ext i j
    have h1 := congrFun (congrFun (N.u_eq hc t) i) j
    have h2 := congrFun (congrFun (N.u_eq hc s) i) j
    rw [hx, hy] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1 h2 ⊢
    linear_combination N.u s 0 0 * h1 - N.u t 0 0 * h2
  have := N.indep {t, s} (by rw [Finset.card_pair hts]; norm_num) c hsum t (by simp)
  rw [ct] at this
  exact hc.corner s this

theorem node_vertical (hc : N.IsChart) (c : F) :
    (univ.filter fun t => N.nx t = c).card ≤ 2 := by
  let K := Submodule.span F (Set.range ![(!![1, 0; c, 0] : Matrix (Fin 2) (Fin 2) F),
    !![0, 1; 0, c]])
  refine N.card_le_of_mem_subspace K 2 ((finrank_range_le_card _).trans (by simp)) (by norm_num)
    _ fun t ht => ?_
  have hx := (mem_filter.mp ht).2
  rw [N.u_eq hc t, hx]
  apply Submodule.smul_mem
  have : (!![1, N.ny t; c, c * N.ny t] : Matrix (Fin 2) (Fin 2) F) =
      (1 : F) • (!![1, 0; c, 0] : Matrix (Fin 2) (Fin 2) F) + N.ny t • !![0, 1; 0, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem node_horizontal (hc : N.IsChart) (c : F) :
    (univ.filter fun t => N.ny t = c).card ≤ 2 := by
  let K := Submodule.span F (Set.range ![(!![1, c; 0, 0] : Matrix (Fin 2) (Fin 2) F),
    !![0, 0; 1, c]])
  refine N.card_le_of_mem_subspace K 2 ((finrank_range_le_card _).trans (by simp)) (by norm_num)
    _ fun t ht => ?_
  have hy := (mem_filter.mp ht).2
  rw [N.u_eq hc t, hy]
  apply Submodule.smul_mem
  have : (!![1, c; N.nx t, N.nx t * c] : Matrix (Fin 2) (Fin 2) F) =
      (1 : F) • (!![1, c; 0, 0] : Matrix (Fin 2) (Fin 2) F) + N.nx t • !![0, 0; 1, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- A nonzero linear functional on `2 × 2` matrices. -/
def planeLin (a b c d : F) : Matrix (Fin 2) (Fin 2) F →ₗ[F] F where
  toFun M := a * M 0 0 + b * M 1 0 + c * M 0 1 + d * M 1 1
  map_add' M M' := by simp; ring
  map_smul' r M := by simp; ring

theorem finrank_ker_planeLin {a b c d : F} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    finrank F (LinearMap.ker (planeLin a b c d)) ≤ 3 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (planeLin a b c d)
  have h4 : finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by rw [Module.finrank_matrix]; simp
  have hr : 1 ≤ finrank F (LinearMap.range (planeLin a b c d)) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    intro h0
    have e (M : Matrix (Fin 2) (Fin 2) F) := LinearMap.congr_fun h0 M
    simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at e
    have := e !![1, 0; 0, 0]; have := e !![0, 0; 1, 0]; have := e !![0, 1; 0, 0]
    have := e !![0, 0; 0, 1]
    simp_all
  omega

theorem node_plane (hc : N.IsChart) (a b c d : F) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (univ.filter fun t => a + b * N.nx t + c * N.ny t + d * (N.nx t * N.ny t) = 0).card ≤ 3 := by
  refine N.card_le_of_mem_subspace _ 3 (finrank_ker_planeLin h) (by norm_num) _ fun t ht => ?_
  have hp := (mem_filter.mp ht).2
  rw [LinearMap.mem_ker, N.u_eq hc t, map_smul]
  simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  simp
  right; linear_combination hp

theorem phi_natDegree (j : Fin 2) : (N.phi j).natDegree ≤ 3 := by
  unfold phi; compute_degree!

theorem psi_natDegree (i : Fin 2) : (N.psi i).natDegree ≤ 3 := by
  unfold psi; compute_degree!

/-- The graph structure of a smooth side in a chart. -/
theorem graph [CharP F 2] [IsAlgClosed F] (hc : N.IsChart) :
    IsCoprime (N.phi 0) (N.phi 1) ∧ Function.Injective N.nx := by
  have hC₂ : (N.phi 0).coeff 3 ≠ 0 ∨ (N.phi 1).coeff 3 ≠ 0 := by
    rw [(N.phi_coeff 0).2.2.2, (N.phi_coeff 1).2.2.2]; exact hc.topP
  have hC₃ : (N.psi 0).coeff 3 ≠ 0 ∨ (N.psi 1).coeff 3 ≠ 0 := by
    rw [(N.psi_coeff 0).2.2.2, (N.psi_coeff 1).2.2.2]; exact hc.topQ
  exact graph_core (N.phi_natDegree 0) (N.phi_natDegree 1) (N.psi_natDegree 0)
    (N.psi_natDegree 1) hC₂ hC₃ N.nx N.ny (N.node_f hc) (N.node_g hc) (N.node_dist hc)
    (N.node_vertical hc) (N.node_horizontal hc) (N.node_plane hc)

end SmoothNodes

end OctonionRank
