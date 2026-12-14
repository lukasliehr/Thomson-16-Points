module
public import Certificates.Fan.Long.L00898
public import Certificates.Fan.Long.L01067
public import Certificates.Fan.Long.L03048
public import Certificates.Fan.Long.L04978
public import Certificates.Fan.Long.L07825
public import Certificates.Fan.Long.L08749
public import Certificates.Fan.Long.L09878
public import Certificates.Fan.Long.L10846
public import Certificates.Fan.Long.L14168
public import Certificates.Fan.Long.L16244
public import Certificates.Fan.Short.S0107
public import Certificates.Fan.Short.S0257
public import Certificates.Fan.Short.S0395
public import Certificates.Fan.Short.S0497
public import Certificates.Fan.Short.S0525
public import Certificates.Fan.Short.S0528
public import Certificates.Fan.Short.S0625
public import Certificates.Graph.Prefix11.R3
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_3_7_0 : segment 3 R3.b7 0 128 :=
  (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 3 R3.b7 0)
    82 (by decide +kernel))
    (@hit8749))
    (@hit4978))
    (@hit10846))
    (@hit8238))
    (@hit16244))
    (@hit9878))
    (@hit7825))
    (@hit16899))
    4 (by decide +kernel))
    (@hit14168))
    (@hit1067))
    (@hit3430))
    (@hit12668))
    1 (by decide +kernel))
    (@hit3048))
    (@hit898))
    (@hit16830))
    (@hit15917))
    1 (by decide +kernel))
    (@hit20014))
    23 (by decide +kernel))

end N16.Graph.Fan
