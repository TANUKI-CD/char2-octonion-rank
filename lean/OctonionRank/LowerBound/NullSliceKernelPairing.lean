import OctonionRank.Autotopy
import OctonionRank.Reductions.Restriction

namespace OctonionRank

variable {F : Type*} [Field F]

theorem zorn_kernel_contraction_at_preimage
    (x y z t : Vec 8 F) (ht : zorn (zornConjugate x) t = y)
    (hz : ∀ v : Vec 8 F, dot z (zorn x v) = 0) :
    ∀ w : Vec 8 F, dot z (zorn w y) = zornPolar x w * dot z t := by
  intro w
  have h := congrArg (dotLinear z) (zorn_reverse_polarized_composition w x t)
  rw [zornPolar_symm w x] at h
  rw [map_add,map_smul,ht,show dotLinear z (zorn x (zorn (zornConjugate w) t)) = 0 from hz _,add_zero] at h
  exact h

theorem zorn_null_kernel_contraction_factor
    (x y z : Vec 8 F) (hx : x ≠ 0) (hNull : zornNorm x = 0)
    (hy : y ∈ (zornLeft x).ker) (hz : ∀ t : Vec 8 F, dot z (zorn x t) = 0) :
    ∃ t : Vec 8 F, zorn (zornConjugate x) t = y ∧
      ∀ w : Vec 8 F, dot z (zorn w y) = zornPolar x w * dot z t := by
  rw [zornLeft_ker_eq_range_conjugate hx hNull] at hy
  obtain ⟨t,ht⟩ := hy
  change zorn (zornConjugate x) t = y at ht
  exact ⟨t,ht,zorn_kernel_contraction_at_preimage x y z t ht hz⟩

theorem zorn_null_kernel_contraction_of_preimage
    (x y z t : Vec 8 F) (ht : zorn (zornConjugate x) t = y)
    (hz : ∀ v : Vec 8 F, dot z (zorn x v) = 0) (hzt : dot z t = 0) :
    ∀ w : Vec 8 F, dot z (zorn w y) = 0 := by
  intro w
  rw [zorn_kernel_contraction_at_preimage x y z t ht hz,hzt,mul_zero]

end OctonionRank
