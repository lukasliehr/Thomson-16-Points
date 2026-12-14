module
public import Certificates.Fan.Short.S0038
public import Certificates.Fan.Short.S0166
public import Certificates.Fan.Short.S0181
public import Certificates.Fan.Short.S0224
public import Certificates.Fan.Short.S0225
public import Certificates.Fan.Short.S0228
public import Certificates.Fan.Short.S0264
public import Certificates.Fan.Short.S0271
public import Certificates.Fan.Short.S0322
public import Certificates.Fan.Short.S0325
public import Certificates.Fan.Short.S0332
public import Certificates.Fan.Short.S0426
public import Certificates.Fan.Short.S0609
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_2688 : segment 1 R1.b7 2688 2816 :=
  (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 2688)
    42 (by decide +kernel))
    (@hit10655))
    (@hit7218))
    1 (by decide +kernel))
    (@hit5323))
    7 (by decide +kernel))
    (@hit5812))
    (@hit10311))
    1 (by decide +kernel))
    (@hit1245))
    2 (by decide +kernel))
    (@hit13651))
    5 (by decide +kernel))
    (@hit8458))
    (@hit7186))
    1 (by decide +kernel))
    (@hit10431))
    (@hit7322))
    2 (by decide +kernel))
    (@hit8694))
    5 (by decide +kernel))
    (@hit19497))
    49 (by decide +kernel))

end N16.Graph.Fan
