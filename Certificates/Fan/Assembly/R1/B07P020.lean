module
public import Certificates.Fan.Long.L01141
public import Certificates.Fan.Short.S0014
public import Certificates.Fan.Short.S0023
public import Certificates.Fan.Short.S0032
public import Certificates.Fan.Short.S0081
public import Certificates.Fan.Short.S0164
public import Certificates.Fan.Short.S0204
public import Certificates.Fan.Short.S0212
public import Certificates.Fan.Short.S0272
public import Certificates.Fan.Short.S0329
public import Certificates.Fan.Short.S0362
public import Certificates.Fan.Short.S0424
public import Certificates.Fan.Short.S0531
public import Certificates.Fan.Short.S0539
public import Certificates.Fan.Short.S0549
public import Certificates.Fan.Short.S0550
public import Certificates.Fan.Short.S0626
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_2560 : segment 1 R1.b7 2560 2688 :=
  (segment.omitSmall (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 2560)
    104 (by decide +kernel))
    (@hit16994))
    (@hit448))
    (@hit13573))
    (@hit1053))
    (@hit8721))
    (@hit17598))
    (@hit5270))
    (@hit10544))
    (@hit6538))
    1 (by decide +kernel))
    (@hit20046))
    (@hit1141))
    (@hit2608))
    (@hit6798))
    (@hit11613))
    (@hit17250))
    (@hit737))
    1 (by decide +kernel))
    (@hit17622))
    5 (by decide +kernel))

end N16.Graph.Fan
