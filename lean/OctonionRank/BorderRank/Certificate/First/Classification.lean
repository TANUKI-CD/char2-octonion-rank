import OctonionRank.BorderRank.Certificate.First.Flags8

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace First

private def anchors : Site → Fin 64 := ![0, 1, 2, 3, 19, 11, 10, 33]

theorem classification {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 0 E)
    (hs : ∀ t, (fun p => tensorCoordinates zornTensor (cycleCoord 0 p t)) ∈ E) : Fits E :=
  from_p0 h (seed_le 0 p0 anchors (by decide +kernel) dim_p0.le E hs)

end First

end OctonionRank.BorderApolarity.Certificate
