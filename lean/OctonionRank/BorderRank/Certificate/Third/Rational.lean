import OctonionRank.BorderRank.Certificate.Third.Paths

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

theorem rational_p1 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p1) : Fits E := by
  exact ⟨0, he⟩

theorem rational_p19 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p19) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p19_0))
  omega

theorem rational_p2 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p2) : Fits E := by
  exact ⟨1, he⟩

theorem rational_p20 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p20) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p20_0))
  omega

theorem rational_p21 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p21) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p21_0))
  omega

theorem rational_p22 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p22) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p22_0))
  omega

theorem rational_p25 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p25) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p25_0))
  omega

theorem rational_p26 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p26) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p26_0))
  omega

theorem rational_p3 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p3) : Fits E := by
  exact ⟨2, he⟩

theorem rational_p4 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p4) : Fits E := by
  exact ⟨3, he⟩

theorem rational_p41 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p41) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p41_0))
  omega

theorem rational_p44 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p44) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p44_0))
  omega

theorem rational_p46 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p46) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p46_1))
  omega

theorem rational_p5 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p5) : Fits E := by
  exact ⟨4, he⟩

theorem rational_p51 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p51) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p51_1))
  omega

theorem rational_p59 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p59) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p59_1))
  omega

theorem rational_p6 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p6) : Fits E := by
  exact ⟨5, he⟩

theorem rational_p60 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p60) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p60_0))
  omega

theorem rational_p61 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p61) : Fits E := by
  have hl := (_h.prolong false).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p61_0))
  omega

theorem rational_p62 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p62) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p62_1))
  omega

theorem rational_p63 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p63) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p63_1))
  omega

theorem rational_p64 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p64) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p64_1))
  omega

theorem rational_p74 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p74) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p74_1))
  omega

theorem rational_p80 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p80) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p80_1))
  omega

theorem rational_p86 {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (_h : PairConditions 2 E) (he : E ≤ pairPlane K p86) : Fits E := by
  have hl := (_h.prolong true).trans ((finrank_mono (prolongation_mono he _)).trans (bound_p86_1))
  omega

end Third

end OctonionRank.BorderApolarity.Certificate
