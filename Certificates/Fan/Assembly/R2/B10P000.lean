module
public import Certificates.Fan.Long.L03922
public import Certificates.Fan.Long.L15388
public import Certificates.Fan.Short.S0065
public import Certificates.Fan.Short.S0545
public import Certificates.Graph.Prefix11.R2
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_2_10_0 : segment 2 R2.b10 0 4 :=
  (segment.push (segment.push (segment.push (segment.push (segment.empty 2 R2.b10 0)
    (@hit3922))
    (@hit15388))
    (@hit17452))
    (@hit2105))

end N16.Graph.Fan
