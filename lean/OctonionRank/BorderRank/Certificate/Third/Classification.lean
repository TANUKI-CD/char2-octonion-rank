import OctonionRank.BorderRank.Certificate.Third.Flags8

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Third

private def anchors : Site → Fin 64 := ![0, 8, 16, 24, 1, 2, 3, 9]

theorem classification {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 2 E)
    (hs : ∀ t, (fun p => tensorCoordinates zornTensor (cycleCoord 2 p t)) ∈ E) : Fits E :=
  from_p0 h (seed_le 2 p0 anchors (by decide +kernel) dim_p0.le E hs)

end Third

end OctonionRank.BorderApolarity.Certificate
