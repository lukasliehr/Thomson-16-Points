module
public import Certificates.Graph.Prefix11.R3
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_3_6_384 : segment 3 R3.b6 384 512 :=
  (segment.omitSmall (segment.empty 3 R3.b6 384)
    128 (by decide +kernel))

end N16.Graph.Fan
