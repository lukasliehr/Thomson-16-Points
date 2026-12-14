module
public import Certificates.Graph.Prefix11.R3
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_3_5_128 : segment 3 R3.b5 128 256 :=
  (segment.omitSmall (segment.empty 3 R3.b5 128)
    128 (by decide +kernel))

end N16.Graph.Fan
