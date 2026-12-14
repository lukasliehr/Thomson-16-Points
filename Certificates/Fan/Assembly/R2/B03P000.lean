module
public import Certificates.Graph.Prefix11.R2
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_2_3_0 : segment 2 R2.b3 0 20 :=
  (segment.omitSmall (segment.empty 2 R2.b3 0)
    20 (by decide +kernel))

end N16.Graph.Fan
