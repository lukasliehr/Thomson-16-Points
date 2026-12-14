module
public import Certificates.Graph.Prefix11.R5
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_5_5_128 : segment 5 R5.b5 128 170 :=
  (segment.omitSmall (segment.empty 5 R5.b5 128)
    42 (by decide +kernel))

end N16.Graph.Fan
