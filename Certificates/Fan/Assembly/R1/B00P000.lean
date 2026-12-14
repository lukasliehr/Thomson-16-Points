module
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_0_0 : segment 1 R1.b0 0 1 :=
  (segment.omitSmall (segment.empty 1 R1.b0 0)
    1 (by decide +kernel))

end N16.Graph.Fan
