module
public import Certificates.Fan.Long.L02248
public import Certificates.Fan.Long.L18654
public import Certificates.Fan.Short.S0018
public import Certificates.Fan.Short.S0029
public import Certificates.Fan.Short.S0032
public import Certificates.Fan.Short.S0063
public import Certificates.Fan.Short.S0082
public import Certificates.Fan.Short.S0134
public import Certificates.Fan.Short.S0148
public import Certificates.Fan.Short.S0149
public import Certificates.Fan.Short.S0156
public import Certificates.Fan.Short.S0164
public import Certificates.Fan.Short.S0220
public import Certificates.Fan.Short.S0252
public import Certificates.Fan.Short.S0280
public import Certificates.Fan.Short.S0292
public import Certificates.Fan.Short.S0307
public import Certificates.Fan.Short.S0312
public import Certificates.Fan.Short.S0335
public import Certificates.Fan.Short.S0354
public import Certificates.Fan.Short.S0383
public import Certificates.Fan.Short.S0384
public import Certificates.Fan.Short.S0386
public import Certificates.Fan.Short.S0394
public import Certificates.Fan.Short.S0437
public import Certificates.Fan.Short.S0521
public import Certificates.Fan.Short.S0562
public import Certificates.Fan.Short.S0566
public import Certificates.Fan.Short.S0587
public import Certificates.Fan.Short.S0595
public import Certificates.Fan.Short.S0608
public import Certificates.Fan.Short.S0619
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_1280 : segment 1 R1.b7 1280 1408 :=
  (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 1280)
    65 (by decide +kernel))
    (@hit4753))
    (@hit19461))
    (@hit12360))
    (@hit2016))
    (@hit12630))
    (@hit8969))
    (@hit10001))
    (@hit7064))
    1 (by decide +kernel))
    (@hit18810))
    (@hit10729))
    1 (by decide +kernel))
    (@hit18142))
    (@hit12312))
    (@hit5003))
    (@hit8083))
    (@hit948))
    (@hit18654))
    (@hit4795))
    (@hit11341))
    (@hit19049))
    (@hit595))
    (@hit9852))
    (@hit13989))
    1 (by decide +kernel))
    (@hit12286))
    (@hit2248))
    (@hit9345))
    (@hit18011))
    (@hit1025))
    (@hit5272))
    (@hit4304))
    (@hit2629))
    1 (by decide +kernel))
    (@hit19836))
    (@hit16688))
    27 (by decide +kernel))

end N16.Graph.Fan
