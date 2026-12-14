module
public import Certificates.Fan.Long.L06726
public import Certificates.Fan.Long.L17545
public import Certificates.Fan.Short.S0025
public import Certificates.Fan.Short.S0047
public import Certificates.Fan.Short.S0051
public import Certificates.Fan.Short.S0072
public import Certificates.Fan.Short.S0126
public import Certificates.Fan.Short.S0285
public import Certificates.Fan.Short.S0289
public import Certificates.Fan.Short.S0297
public import Certificates.Fan.Short.S0304
public import Certificates.Fan.Short.S0305
public import Certificates.Fan.Short.S0316
public import Certificates.Fan.Short.S0324
public import Certificates.Fan.Short.S0332
public import Certificates.Fan.Short.S0431
public import Certificates.Fan.Short.S0450
public import Certificates.Fan.Short.S0459
public import Certificates.Fan.Short.S0478
public import Certificates.Fan.Short.S0530
public import Certificates.Fan.Short.S0571
public import Certificates.Fan.Short.S0626
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_2816 : segment 1 R1.b7 2816 2944 :=
  (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 2816)
    38 (by decide +kernel))
    (@hit10119))
    (@hit14425))
    (@hit4043))
    (@hit10631))
    (@hit9740))
    (@hit805))
    (@hit15323))
    (@hit10396))
    (@hit9772))
    (@hit20040))
    (@hit9507))
    1 (by decide +kernel))
    (@hit9265))
    29 (by decide +kernel))
    (@hit6726))
    (@hit2312))
    (@hit16984))
    1 (by decide +kernel))
    (@hit17545))
    (@hit10143))
    (@hit9142))
    23 (by decide +kernel))
    (@hit1633))
    (@hit1520))
    (@hit14689))
    (@hit13812))
    13 (by decide +kernel))
    (@hit18278))

end N16.Graph.Fan
