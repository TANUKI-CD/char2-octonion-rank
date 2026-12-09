import OctonionRank.LowerBound.GaleCompression
import OctonionRank.LowerBound.GaleOverlap

namespace OctonionRank

open Module
open scoped BigOperators

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem coefficient_functional_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Dual F (ι → F)) :
    g = ∑ i, g (Pi.single i 1) • LinearMap.proj i := by
  apply LinearMap.ext
  intro x
  have hx : (∑ i, x i • (Pi.single i 1 : ι → F)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  calc
    g x = g (∑ i, x i • (Pi.single i 1 : ι → F)) := congrArg g hx.symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        mul_comm]

theorem finrank_pi_rows_eq_finrank_range {ι : Type*} [Fintype ι] [Module.Finite F V]
    (f : V →ₗ[F] (ι → F)) :
    finrank F (Submodule.span F (Set.range fun i => (LinearMap.proj i).comp f)) =
      finrank F f.range := by
  classical
  have h : Submodule.span F (Set.range fun i => (LinearMap.proj i).comp f) = f.dualMap.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨LinearMap.proj i,rfl⟩
    · rintro _ ⟨g,rfl⟩
      rw [coefficient_functional_eq_sum g, map_sum]
      let W := Submodule.span F (Set.range fun i => (LinearMap.proj i).comp f)
      apply W.sum_mem
      intro i _
      rw [map_smul]
      exact W.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [h, LinearMap.finrank_range_dualMap_eq_finrank_range]

theorem dual_evaluation_pi_same_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite F V] (f : V →ₗ[F] Dual F (ι → F)) :
    finrank F ((LinearMap.pi fun i => (Module.Dual.eval F (ι → F) (Pi.single i 1)).comp f).range) =
      finrank F f.range := by
  let g : V →ₗ[F] (ι → F) :=
    LinearMap.pi fun i => (Module.Dual.eval F (ι → F) (Pi.single i 1)).comp f
  have hKer : g.ker = f.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      have h' (i : ι) : f x (Pi.single i 1) = 0 := congrFun h i
      rw [coefficient_functional_eq_sum (f x)]
      simp [h']
    · intro h
      funext i
      change f x (Pi.single i 1) = 0
      rw [h]
      rfl
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [hKer] at hg
  change finrank F g.range = _
  omega

end OctonionRank
