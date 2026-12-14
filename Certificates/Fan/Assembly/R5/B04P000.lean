module
public import Certificates.Graph.Prefix11.R5
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_5_4_0 : segment 5 R5.b4 0 53 :=
  (segment.omitSmall (segment.empty 5 R5.b4 0)
    53 (by decide +kernel))

end N16.Graph.Fan
