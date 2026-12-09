import OctonionRank.BorderRank.Certificate.Second.Flags8

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

namespace Second

private def anchors : Site → Fin 64 := ![0, 22, 14, 13, 4, 5, 6, 36]

theorem classification {K : Type*} [Field K] [CharP K 2] {E : PairSpace K} (h : PairConditions 1 E)
    (hs : ∀ t, (fun p => tensorCoordinates zornTensor (cycleCoord 1 p t)) ∈ E) : Fits E :=
  from_p0 h (seed_le 1 p0 anchors (by decide +kernel) dim_p0.le E hs)

end Second

end OctonionRank.BorderApolarity.Certificate
