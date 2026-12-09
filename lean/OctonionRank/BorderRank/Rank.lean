import OctonionRank.BorderRank.Basic

namespace OctonionRank
open MvPolynomial
variable {F : Type*} [Field F] {m n p r s : ℕ} {T : Tensor m n p F}

/-- The least length whose affine secant cone contains the tensor. -/
noncomputable def borderRank (T : Tensor m n p F) := sInf {t | BorderRankLE T t}

theorem BorderRankLE.mono (h : BorderRankLE T r) (hrs : r ≤ s) : BorderRankLE T s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  intro f hf
  apply h
  let v (j : DecompositionVariable m n p (r+d)) : MvPolynomial (DecompositionVariable m n p r) F :=
    Fin.addCases (fun t => X (t,j.2)) (fun _ => 0) j.1
  have he (i : TensorCoordinate m n p) :
      bind₁ v (genericDecomposition m n p (r+d) i) = genericDecomposition m n p r i := by
    simp [genericDecomposition, Fin.sum_univ_add, v, bind₁_X_right]
  have hzero := congrArg (bind₁ v) hf
  simpa only [bind₁_bind₁, he, map_zero] using hzero

theorem borderRank_le_iff : borderRank T ≤ r ↔ BorderRankLE T r := by
  have hne : {t | BorderRankLE T t}.Nonempty :=
    ⟨_, borderRankLE_of_decomposition (canonicalDecomposition T)⟩
  exact ⟨fun hr => (Nat.sInf_mem hne : BorderRankLE T (borderRank T)).mono hr,
    fun hr => Nat.sInf_le hr⟩

end OctonionRank
