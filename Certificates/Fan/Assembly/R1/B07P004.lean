module
public import Certificates.Fan.Long.L01464
public import Certificates.Fan.Long.L03040
public import Certificates.Fan.Long.L08864
public import Certificates.Fan.Long.L10183
public import Certificates.Fan.Long.L12251
public import Certificates.Fan.Long.L12990
public import Certificates.Fan.Long.L14741
public import Certificates.Fan.Long.L16216
public import Certificates.Fan.Long.L18485
public import Certificates.Fan.Short.S0109
public import Certificates.Fan.Short.S0121
public import Certificates.Fan.Short.S0129
public import Certificates.Fan.Short.S0136
public import Certificates.Fan.Short.S0162
public import Certificates.Fan.Short.S0180
public import Certificates.Fan.Short.S0216
public import Certificates.Fan.Short.S0227
public import Certificates.Fan.Short.S0244
public import Certificates.Fan.Short.S0248
public import Certificates.Fan.Short.S0266
public import Certificates.Fan.Short.S0303
public import Certificates.Fan.Short.S0317
public import Certificates.Fan.Short.S0358
public import Certificates.Fan.Short.S0368
public import Certificates.Fan.Short.S0410
public import Certificates.Fan.Short.S0415
public import Certificates.Fan.Short.S0426
public import Certificates.Fan.Short.S0432
public import Certificates.Fan.Short.S0441
public import Certificates.Fan.Short.S0447
public import Certificates.Fan.Short.S0456
public import Certificates.Fan.Short.S0533
public import Certificates.Fan.Short.S0552
public import Certificates.Fan.Short.S0565
public import Certificates.Fan.Short.S0568
public import Certificates.Fan.Short.S0613
public import Certificates.Fan.Short.S0624
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_512 : segment 1 R1.b7 512 640 :=
  (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 512)
    44 (by decide +kernel))
    (@hit14741))
    (@hit3891))
    (@hit17664))
    1 (by decide +kernel))
    (@hit12990))
    (@hit5762))
    (@hit13655))
    5 (by decide +kernel))
    (@hit18485))
    (@hit7833))
    (@hit8532))
    (@hit14329))
    1 (by decide +kernel))
    (@hit3040))
    (@hit3508))
    33 (by decide +kernel))
    (@hit5191))
    (@hit18189))
    (@hit14623))
    (@hit19970))
    1 (by decide +kernel))
    (@hit17058))
    (@hit18087))
    (@hit8864))
    (@hit4379))
    (@hit7265))
    (@hit13283))
    (@hit4137))
    (@hit19640))
    (@hit9717))
    (@hit14115))
    (@hit7964))
    1 (by decide +kernel))
    (@hit13843))
    (@hit12251))
    (@hit10183))
    (@hit11806))
    (@hit10156))
    (@hit13122))
    (@hit6935))
    (@hit1464))
    3 (by decide +kernel))
    (@hit11474))
    (@hit16216))
    2 (by decide +kernel))

end N16.Graph.Fan
