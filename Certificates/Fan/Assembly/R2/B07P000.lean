module
public import Certificates.Fan.Long.L13854
public import Certificates.Fan.Long.L15883
public import Certificates.Fan.Long.L18346
public import Certificates.Fan.Long.L19075
public import Certificates.Fan.Short.S0050
public import Certificates.Fan.Short.S0105
public import Certificates.Fan.Short.S0141
public import Certificates.Fan.Short.S0226
public import Certificates.Fan.Short.S0425
public import Certificates.Fan.Short.S0426
public import Certificates.Fan.Short.S0617
public import Certificates.Graph.Prefix11.R2
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_2_7_0 : segment 2 R2.b7 0 128 :=
  (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.empty 2 R2.b7 0)
    51 (by decide +kernel))
    (@hit13854))
    (@hit19770))
    10 (by decide +kernel))
    (@hit13609))
    (@hit19075))
    (@hit4519))
    1 (by decide +kernel))
    (@hit18346))
    (@hit7251))
    (@hit1617))
    1 (by decide +kernel))
    (@hit15883))
    29 (by decide +kernel))
    (@hit3361))
    13 (by decide +kernel))
    (@hit13640))
    12 (by decide +kernel))

end N16.Graph.Fan
