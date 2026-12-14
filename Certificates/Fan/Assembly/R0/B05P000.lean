module
public import Certificates.Graph.Prefix11.R0
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_0_5_0 : segment 0 R0.b5 0 95 :=
  (segment.omitSmall (segment.empty 0 R0.b5 0)
    95 (by decide +kernel))

end N16.Graph.Fan
