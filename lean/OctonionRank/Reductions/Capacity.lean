import OctonionRank.Reductions.Restriction

namespace OctonionRank

variable {R : Type*} [CommRing R] {m n k p r : ℕ} {T : Tensor m n k R}

/-- A certified restriction lower bound bounds the killed positions. -/
theorem capacity_inequality (d : Decomposition T r) (W : Fin m → Fin p → R)
    (b : ℕ) (hb : b ≤ tensorRank (restrictTensor T W)) :
    (killedTerms d W).card + b ≤ r := by
  have hkill := restriction_kills_terms d W
  have hcard : (killedTerms d W).card ≤ r := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  omega

/-- The capacity inequality for a subspace `C` of first-mode covectors: the number of terms whose
first factor lies in `C`, plus a lower bound `b` on the rank of the restriction, is at most
`r`. -/
theorem capacity_subspace_inequality {F : Type*} [Field F] {T : Tensor m n k F}
    (d : Decomposition T r) (C : Submodule F (Module.Dual F (Vec m F)))
    (W : Matrix (Fin m) (Fin p) F)
    (hW : LinearMap.range W.mulVecLin = C.dualCoannihilator)
    (b : ℕ) (hb : b ≤ tensorRank (restrictTensor T W)) :
    (firstFactorTerms d C).card + b ≤ r := by
  classical
  have hkill := restriction_subspace_bound d C W hW
  have hcard : (firstFactorTerms d C).card ≤ r := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  omega

end OctonionRank
