import OctonionRank.BorderRank.Degeneration
import OctonionRank.BorderRank.Rank
import OctonionRank.BorderRank.Certificate.First.Classification
import OctonionRank.BorderRank.Certificate.Second.Classification
import OctonionRank.BorderRank.Certificate.Third.Classification
import OctonionRank.BorderRank.Certificate.Common.Bound

/-! Exact geometric border rank of split octonion multiplication. -/
namespace OctonionRank
open Module Submodule BorderApolarity BorderApolarity.Certificate

theorem zorn_not_borderRankLE_fifteen {F : Type*} [Field F] [CharP F 2] :
    ¬ BorderRankLE (zornTensor : Tensor 8 8 8 F) 15 := by
  intro h
  obtain ⟨V, hchar, E, H, hg, hs⟩ := zorn_fixed_spaces h
  let K := IsLocalRing.ResidueField V
  let : CharP (IsLocalRing.ResidueField V) 2 := hchar
  have hp (a : Mode) : PairConditions a (E a) :=
    ⟨H.dimension a, ⟨hg a, fun r => (hs r a).le⟩, H.prolong a⟩
  obtain ⟨i, hi⟩ := First.classification (hp 0) (H.slices 0)
  obtain ⟨j, hj⟩ := Second.classification (hp 1) (H.slices 1)
  obtain ⟨k, hk⟩ := Third.classification (hp 2) (H.slices 2)
  let P : Mode → PairPartition := ![First.family i, Second.family j, Third.family k]
  have hle (a : Mode) : E a ≤ pairPlane K (P a) := by
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
  have hc : tripleIntersection E ≤ tripleIntersection (fun a => pairPlane K (P a)) :=
    fun _ hx a t => hle a (hx a t)
  have hu := H.common.trans ((finrank_mono hc).trans (common_bound i j k))
  omega

/-- The upper degeneration is defined over the prime field. The lower
bound holds after arbitrary extension in characteristic two. -/
theorem borderRank_eq_16_characteristicTwo {F : Type*} [Field F] [CharP F 2] :
    borderRank (zornTensor : Tensor 8 8 8 F) = 16 := by
  have hu := borderRank_le_iff.mpr (borderRank_le_16_characteristicTwo (F := F))
  have hl := mt borderRank_le_iff.mp (zorn_not_borderRankLE_fifteen (F := F))
  omega

/-- The same minimum is attained by a Laurent-series degeneration over the
ground field, including when that field is finite. -/
theorem zorn_least_laurent_length {F : Type*} [Field F] [CharP F 2] :
    IsLeast {r | HasLaurentDegeneration (zornTensor : Tensor 8 8 8 F) r} 16 := by
  refine ⟨zorn_laurentDegeneration_sixteen, fun r hr => ?_⟩
  rw [← borderRank_eq_16_characteristicTwo (F := F)]
  exact borderRank_le_iff.mpr (HasLaurentDegeneration.borderRankLE hr)

end OctonionRank
