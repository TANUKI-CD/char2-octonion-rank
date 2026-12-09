import OctonionRank.BorderRank.Certificate.Second.Paths

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

theorem rational_p1 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p1) : Fits E := by
  exact ⟨0, he⟩

theorem rational_p19 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p19) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p19_0))
  omega

theorem rational_p2 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p2) : Fits E := by
  exact ⟨1, he⟩

theorem rational_p20 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p20) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p20_0))
  omega

theorem rational_p21 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p21) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p21_0))
  omega

theorem rational_p22 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p22) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p22_0))
  omega

theorem rational_p3 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p3) : Fits E := by
  exact ⟨2, he⟩

theorem rational_p30 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p30) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p30_0))
  omega

theorem rational_p31 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p31) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p31_0))
  omega

theorem rational_p37 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p37) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p37_1))
  omega

theorem rational_p39 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p39) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p39_1))
  omega

theorem rational_p4 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p4) : Fits E := by
  exact ⟨3, he⟩

theorem rational_p46 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p46) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p46_0))
  omega

theorem rational_p5 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p5) : Fits E := by
  exact ⟨4, he⟩

theorem rational_p51 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p51) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p51_0))
  omega

theorem rational_p59 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p59) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p59_1))
  omega

theorem rational_p6 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p6) : Fits E := by
  exact ⟨5, he⟩

theorem rational_p60 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p60) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p60_1))
  omega

theorem rational_p64 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p64) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p64_1))
  omega

theorem rational_p68 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p68) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p68_1))
  omega

theorem rational_p77 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p77) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p77_0))
  omega

theorem rational_p78 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p78) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p78_0))
  omega

theorem rational_p79 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p79) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p79_1))
  omega

theorem rational_p80 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p80) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p80_1))
  omega

theorem rational_p86 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 1 E) (he : E ≤ pairPlane K p86) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p86_1))
  omega

end Second

end OctonionRank.BorderApolarity.Certificate
