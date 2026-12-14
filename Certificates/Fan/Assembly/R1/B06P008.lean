module
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_6_1024 : segment 1 R1.b6 1024 1152 :=
  (segment.omitSmall (segment.empty 1 R1.b6 1024)
    128 (by decide +kernel))

end N16.Graph.Fan
