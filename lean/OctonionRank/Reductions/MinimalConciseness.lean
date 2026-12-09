import OctonionRank.Reductions.Restriction

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] {m n k r : ℕ} {T : Tensor m n k F}

theorem tensorRank_lt_of_zero_term (d : Decomposition T r) (j : Fin r)
    (hz : ∀ i l o, d.a j i * d.b j l * d.c j o = 0) :
    tensorRank T < r := by
  classical
  let S : Finset (Fin r) := Finset.univ.erase j
  have hS : S.card < r := by
    have hmem : j ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
    simpa [S] using Finset.card_erase_lt_of_mem hmem
  apply lt_of_le_of_lt _ hS
  refine tensorRank_le ({
    a i := d.a (S.equivFin.symm i)
    b i := d.b (S.equivFin.symm i)
    c i := d.c (S.equivFin.symm i)
    coefficients i l o := ?_
  } : Decomposition T S.card)
  rw [← Equiv.sum_comp S.equivFin]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_coe_sort S (fun t : Fin r => d.a t i * d.b t l * d.c t o), d.coefficients]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro t _ ht
  have he : t = j := by simpa [S] using ht
  rw [he, hz]

theorem output_factor_mem_of_minimal (d : Decomposition T r) (hr : tensorRank T = r)
    (U : Submodule F (Vec k F)) (hU : ∀ x y, eval T x y ∈ U) (j : Fin r) :
    d.c j ∈ U := by
  by_contra hne
  have hsep : ∃ f ∈ U.dualAnnihilator, f (d.c j) ≠ 0 := by
    by_contra! h
    apply hne
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U),
      Submodule.mem_dualCoannihilator]
    exact h
  obtain ⟨f, hfU, hf⟩ := hsep
  let L := LinearMap.id - f.smulRight ((f (d.c j))⁻¹ • d.c j)
  have hL (x : Vec k F) : L x = x - (f x / f (d.c j)) • d.c j := by
    change x - f x • ((f (d.c j))⁻¹ • d.c j) = _
    rw [smul_smul, div_eq_mul_inv]
  have hFix (x : Vec k F) (hx : x ∈ U) : L x = x := by
    rw [Submodule.mem_dualAnnihilator] at hfU
    have hfx := hfU x hx
    rw [hL, hfx, zero_div, zero_smul, sub_zero]
  have hZero : L (d.c j) = 0 := by
    rw [hL, div_self hf, one_smul, sub_self]
  let d' : Decomposition T r := Decomposition.ofEval d.a d.b
    (fun i => L (d.c i)) (by
      intro x y
      rw [← hFix _ (hU x y), d.eval_eq]
      have he : (fun o => ∑ i, dot (d.a i) x * dot (d.b i) y * d.c i o) =
          ∑ i, (dot (d.a i) x * dot (d.b i) y) • d.c i := by
        funext o
        simp [Finset.sum_apply]
      rw [he, map_sum]
      simp only [map_smul]
      funext o
      simp [Finset.sum_apply])
  have hs := tensorRank_lt_of_zero_term d' j (fun i l o => by simp [d', Decomposition.ofEval, hZero])
  omega

theorem second_factor_vanishes_at_common_kernel_of_minimal
    (d : Decomposition T r) (hr : tensorRank T = r)
    (y : Vec n F) (hy : ∀ x, eval T x y = 0) (j : Fin r) :
    dot (d.b j) y = 0 := by
  by_contra hne
  let b (i : Fin r) := d.b i - (dot (d.b i) y / dot (d.b j) y) • d.b j
  have hb : b j = 0 := by
    change d.b j - (dot (d.b j) y / dot (d.b j) y) • d.b j = 0
    rw [div_self hne, one_smul, sub_self]
  have hEval x (z : Vec n F) (s : F) :
      eval T x (z - s • y) = eval T x z - s • eval T x y := by
    funext o
    simp only [eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    apply congrArg (fun u : F => (∑ i, ∑ j, T i j o * x i * z j) - u)
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let d' : Decomposition T r := Decomposition.ofEval d.a b d.c (by
    intro x z
    let s := dot (d.b j) z / dot (d.b j) y
    have ht : eval T x (z - s • y) = eval T x z := by
      rw [hEval, hy, smul_zero, sub_zero]
    rw [← ht, d.eval_eq]
    funext o
    apply Finset.sum_congr rfl
    intro i _
    have hbi : dot (d.b i) (z - s • y) = dot (b i) z := by
      change dotLinear (d.b i) (z - s • y) = _
      rw [map_sub, map_smul]
      have hDot (a b : Vec n F) : dot a b = dot b a := by
        simp only [dot, mul_comm]
      rw [hDot (b i) z]
      change dot (d.b i) z - s * dot (d.b i) y =
        dotLinear z (d.b i - (dot (d.b i) y / dot (d.b j) y) • d.b j)
      rw [map_sub, map_smul]
      change dot (d.b i) z - s * dot (d.b i) y =
        dot z (d.b i) - (dot (d.b i) y / dot (d.b j) y) * dot z (d.b j)
      rw [hDot z (d.b i), hDot z (d.b j)]
      dsimp only [s]
      ring
    rw [hbi])
  have hs := tensorRank_lt_of_zero_term d' j (fun i l o => by simp [d', Decomposition.ofEval, hb])
  omega

end OctonionRank
