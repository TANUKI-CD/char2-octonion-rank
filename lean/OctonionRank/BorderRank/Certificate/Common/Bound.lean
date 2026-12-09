import OctonionRank.BorderRank.Certificate.Common.C00
import OctonionRank.BorderRank.Certificate.Common.C01
import OctonionRank.BorderRank.Certificate.Common.C02
import OctonionRank.BorderRank.Certificate.Common.C03
import OctonionRank.BorderRank.Certificate.Common.C04
import OctonionRank.BorderRank.Certificate.Common.C05
import OctonionRank.BorderRank.Certificate.Common.C10
import OctonionRank.BorderRank.Certificate.Common.C11
import OctonionRank.BorderRank.Certificate.Common.C12
import OctonionRank.BorderRank.Certificate.Common.C13
import OctonionRank.BorderRank.Certificate.Common.C14
import OctonionRank.BorderRank.Certificate.Common.C15
import OctonionRank.BorderRank.Certificate.Common.C20
import OctonionRank.BorderRank.Certificate.Common.C21
import OctonionRank.BorderRank.Certificate.Common.C22
import OctonionRank.BorderRank.Certificate.Common.C23
import OctonionRank.BorderRank.Certificate.Common.C24
import OctonionRank.BorderRank.Certificate.Common.C25
import OctonionRank.BorderRank.Certificate.Common.C30
import OctonionRank.BorderRank.Certificate.Common.C31
import OctonionRank.BorderRank.Certificate.Common.C32
import OctonionRank.BorderRank.Certificate.Common.C33
import OctonionRank.BorderRank.Certificate.Common.C34
import OctonionRank.BorderRank.Certificate.Common.C35
import OctonionRank.BorderRank.Certificate.Common.C40
import OctonionRank.BorderRank.Certificate.Common.C41
import OctonionRank.BorderRank.Certificate.Common.C42
import OctonionRank.BorderRank.Certificate.Common.C43
import OctonionRank.BorderRank.Certificate.Common.C44
import OctonionRank.BorderRank.Certificate.Common.C45
import OctonionRank.BorderRank.Certificate.Common.C50
import OctonionRank.BorderRank.Certificate.Common.C51
import OctonionRank.BorderRank.Certificate.Common.C52
import OctonionRank.BorderRank.Certificate.Common.C53
import OctonionRank.BorderRank.Certificate.Common.C54
import OctonionRank.BorderRank.Certificate.Common.C55

/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/
set_option Elab.async false

namespace OctonionRank.BorderApolarity.Certificate
open BorderPartition Module Submodule

set_option maxHeartbeats 2000000

theorem common_bound {K : Type*} [Field K] (i j k : Fin 6) : finrank K
    (tripleIntersection (fun a => pairPlane K ((![First.family i, Second.family j, Third.family k] : Mode → PairPartition) a))) ≤ 14 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact Common00.cut0
  · exact Common00.cut1
  · exact Common00.cut2
  · exact Common00.cut3
  · exact Common00.cut4
  · exact Common00.cut5
  · exact Common01.cut0
  · exact Common01.cut1
  · exact Common01.cut2
  · exact Common01.cut3
  · exact Common01.cut4
  · exact Common01.cut5
  · exact Common02.cut0
  · exact Common02.cut1
  · exact Common02.cut2
  · exact Common02.cut3
  · exact Common02.cut4
  · exact Common02.cut5
  · exact Common03.cut0
  · exact Common03.cut1
  · exact Common03.cut2
  · exact Common03.cut3
  · exact Common03.cut4
  · exact Common03.cut5
  · exact Common04.cut0
  · exact Common04.cut1
  · exact Common04.cut2
  · exact Common04.cut3
  · exact Common04.cut4
  · exact Common04.cut5
  · exact Common05.cut0
  · exact Common05.cut1
  · exact Common05.cut2
  · exact Common05.cut3
  · exact Common05.cut4
  · exact Common05.cut5
  · exact Common10.cut0
  · exact Common10.cut1
  · exact Common10.cut2
  · exact Common10.cut3
  · exact Common10.cut4
  · exact Common10.cut5
  · exact Common11.cut0
  · exact Common11.cut1
  · exact Common11.cut2
  · exact Common11.cut3
  · exact Common11.cut4
  · exact Common11.cut5
  · exact Common12.cut0
  · exact Common12.cut1
  · exact Common12.cut2
  · exact Common12.cut3
  · exact Common12.cut4
  · exact Common12.cut5
  · exact Common13.cut0
  · exact Common13.cut1
  · exact Common13.cut2
  · exact Common13.cut3
  · exact Common13.cut4
  · exact Common13.cut5
  · exact Common14.cut0
  · exact Common14.cut1
  · exact Common14.cut2
  · exact Common14.cut3
  · exact Common14.cut4
  · exact Common14.cut5
  · exact Common15.cut0
  · exact Common15.cut1
  · exact Common15.cut2
  · exact Common15.cut3
  · exact Common15.cut4
  · exact Common15.cut5
  · exact Common20.cut0
  · exact Common20.cut1
  · exact Common20.cut2
  · exact Common20.cut3
  · exact Common20.cut4
  · exact Common20.cut5
  · exact Common21.cut0
  · exact Common21.cut1
  · exact Common21.cut2
  · exact Common21.cut3
  · exact Common21.cut4
  · exact Common21.cut5
  · exact Common22.cut0
  · exact Common22.cut1
  · exact Common22.cut2
  · exact Common22.cut3
  · exact Common22.cut4
  · exact Common22.cut5
  · exact Common23.cut0
  · exact Common23.cut1
  · exact Common23.cut2
  · exact Common23.cut3
  · exact Common23.cut4
  · exact Common23.cut5
  · exact Common24.cut0
  · exact Common24.cut1
  · exact Common24.cut2
  · exact Common24.cut3
  · exact Common24.cut4
  · exact Common24.cut5
  · exact Common25.cut0
  · exact Common25.cut1
  · exact Common25.cut2
  · exact Common25.cut3
  · exact Common25.cut4
  · exact Common25.cut5
  · exact Common30.cut0
  · exact Common30.cut1
  · exact Common30.cut2
  · exact Common30.cut3
  · exact Common30.cut4
  · exact Common30.cut5
  · exact Common31.cut0
  · exact Common31.cut1
  · exact Common31.cut2
  · exact Common31.cut3
  · exact Common31.cut4
  · exact Common31.cut5
  · exact Common32.cut0
  · exact Common32.cut1
  · exact Common32.cut2
  · exact Common32.cut3
  · exact Common32.cut4
  · exact Common32.cut5
  · exact Common33.cut0
  · exact Common33.cut1
  · exact Common33.cut2
  · exact Common33.cut3
  · exact Common33.cut4
  · exact Common33.cut5
  · exact Common34.cut0
  · exact Common34.cut1
  · exact Common34.cut2
  · exact Common34.cut3
  · exact Common34.cut4
  · exact Common34.cut5
  · exact Common35.cut0
  · exact Common35.cut1
  · exact Common35.cut2
  · exact Common35.cut3
  · exact Common35.cut4
  · exact Common35.cut5
  · exact Common40.cut0
  · exact Common40.cut1
  · exact Common40.cut2
  · exact Common40.cut3
  · exact Common40.cut4
  · exact Common40.cut5
  · exact Common41.cut0
  · exact Common41.cut1
  · exact Common41.cut2
  · exact Common41.cut3
  · exact Common41.cut4
  · exact Common41.cut5
  · exact Common42.cut0
  · exact Common42.cut1
  · exact Common42.cut2
  · exact Common42.cut3
  · exact Common42.cut4
  · exact Common42.cut5
  · exact Common43.cut0
  · exact Common43.cut1
  · exact Common43.cut2
  · exact Common43.cut3
  · exact Common43.cut4
  · exact Common43.cut5
  · exact Common44.cut0
  · exact Common44.cut1
  · exact Common44.cut2
  · exact Common44.cut3
  · exact Common44.cut4
  · exact Common44.cut5
  · exact Common45.cut0
  · exact Common45.cut1
  · exact Common45.cut2
  · exact Common45.cut3
  · exact Common45.cut4
  · exact Common45.cut5
  · exact Common50.cut0
  · exact Common50.cut1
  · exact Common50.cut2
  · exact Common50.cut3
  · exact Common50.cut4
  · exact Common50.cut5
  · exact Common51.cut0
  · exact Common51.cut1
  · exact Common51.cut2
  · exact Common51.cut3
  · exact Common51.cut4
  · exact Common51.cut5
  · exact Common52.cut0
  · exact Common52.cut1
  · exact Common52.cut2
  · exact Common52.cut3
  · exact Common52.cut4
  · exact Common52.cut5
  · exact Common53.cut0
  · exact Common53.cut1
  · exact Common53.cut2
  · exact Common53.cut3
  · exact Common53.cut4
  · exact Common53.cut5
  · exact Common54.cut0
  · exact Common54.cut1
  · exact Common54.cut2
  · exact Common54.cut3
  · exact Common54.cut4
  · exact Common54.cut5
  · exact Common55.cut0
  · exact Common55.cut1
  · exact Common55.cut2
  · exact Common55.cut3
  · exact Common55.cut4
  · exact Common55.cut5
end OctonionRank.BorderApolarity.Certificate
