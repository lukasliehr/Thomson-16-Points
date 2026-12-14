module
public import Certificates.Fan.Long.L00552
public import Certificates.Fan.Short.S0077
public import Certificates.Fan.Short.S0100
public import Certificates.Fan.Short.S0248
public import Certificates.Fan.Short.S0416
public import Certificates.Fan.Short.S0429
public import Certificates.Fan.Short.S0567
public import Certificates.Fan.Short.S0613
public import Certificates.Graph.Prefix11.R2
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_2_7_128 : segment 2 R2.b7 128 189 :=
  (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 2 R2.b7 128)
    1 (by decide +kernel))
    (@hit19621))
    (@hit18161))
    (@hit13748))
    (@hit3229))
    (@hit552))
    (@hit7960))
    (@hit2468))
    31 (by decide +kernel))
    (@hit13317))
    21 (by decide +kernel))

end N16.Graph.Fan
