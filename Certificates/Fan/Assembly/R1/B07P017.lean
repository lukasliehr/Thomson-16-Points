module
public import Certificates.Fan.Long.L00140
public import Certificates.Fan.Long.L06709
public import Certificates.Fan.Short.S0042
public import Certificates.Fan.Short.S0209
public import Certificates.Fan.Short.S0236
public import Certificates.Fan.Short.S0329
public import Certificates.Fan.Short.S0417
public import Certificates.Fan.Short.S0481
public import Certificates.Fan.Short.S0511
public import Certificates.Fan.Short.S0514
public import Certificates.Fan.Short.S0517
public import Certificates.Fan.Short.S0544
public import Certificates.Fan.Short.S0625
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_2176 : segment 1 R1.b7 2176 2304 :=
  (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.empty 1 R1.b7 2176)
    (@hit140))
    (@hit6709))
    (@hit13371))
    (@hit10548))
    (@hit1359))
    (@hit16371))
    108 (by decide +kernel))
    (@hit17429))
    (@hit20017))
    (@hit6689))
    1 (by decide +kernel))
    (@hit16544))
    (@hit15408))
    1 (by decide +kernel))
    (@hit16449))
    (@hit7574))
    5 (by decide +kernel))

end N16.Graph.Fan
