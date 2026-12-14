module
public import Certificates.Fan.Short.S0170
public import Certificates.Fan.Short.S0191
public import Certificates.Fan.Short.S0271
public import Certificates.Fan.Short.S0418
public import Certificates.Fan.Short.S0460
public import Certificates.Fan.Short.S0478
public import Certificates.Fan.Short.S0544
public import Certificates.Fan.Short.S0620
public import Certificates.Graph.Prefix11.R3
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_3_7_1536 : segment 3 R3.b7 1536 1584 :=
  (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 3 R3.b7 1536)
    37 (by decide +kernel))
    (@hit19869))
    (@hit6134))
    (@hit14723))
    1 (by decide +kernel))
    (@hit8696))
    (@hit13386))
    1 (by decide +kernel))
    (@hit17432))
    (@hit15296))
    (@hit5462))
    1 (by decide +kernel))

end N16.Graph.Fan
