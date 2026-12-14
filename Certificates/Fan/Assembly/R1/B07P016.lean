module
public import Certificates.Fan.Long.L01702
public import Certificates.Fan.Long.L04458
public import Certificates.Fan.Long.L09486
public import Certificates.Fan.Long.L11090
public import Certificates.Fan.Long.L11322
public import Certificates.Fan.Long.L11808
public import Certificates.Fan.Long.L13177
public import Certificates.Fan.Long.L17118
public import Certificates.Fan.Long.L17528
public import Certificates.Fan.Long.L17785
public import Certificates.Fan.Long.L18930
public import Certificates.Fan.Short.S0055
public import Certificates.Fan.Short.S0094
public import Certificates.Fan.Short.S0112
public import Certificates.Fan.Short.S0131
public import Certificates.Fan.Short.S0210
public import Certificates.Fan.Short.S0238
public import Certificates.Fan.Short.S0244
public import Certificates.Fan.Short.S0250
public import Certificates.Fan.Short.S0263
public import Certificates.Fan.Short.S0269
public import Certificates.Fan.Short.S0300
public import Certificates.Fan.Short.S0337
public import Certificates.Fan.Short.S0369
public import Certificates.Fan.Short.S0370
public import Certificates.Fan.Short.S0412
public import Certificates.Fan.Short.S0413
public import Certificates.Fan.Short.S0422
public import Certificates.Fan.Short.S0439
public import Certificates.Fan.Short.S0539
public import Certificates.Fan.Short.S0570
public import Certificates.Fan.Short.S0576
public import Certificates.Fan.Short.S0610
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_2048 : segment 1 R1.b7 2048 2176 :=
  (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 2048)
    78 (by decide +kernel))
    (@hit3011))
    (@hit7814))
    1 (by decide +kernel))
    (@hit11322))
    (@hit11869))
    (@hit3609))
    (@hit7637))
    (@hit17269))
    1 (by decide +kernel))
    (@hit18930))
    (@hit6738))
    (@hit9612))
    (@hit18243))
    (@hit8631))
    6 (by decide +kernel))
    (@hit13177))
    (@hit13225))
    (@hit4202))
    (@hit18435))
    (@hit13214))
    (@hit19530))
    (@hit8441))
    7 (by decide +kernel))
    (@hit9486))
    (@hit11090))
    (@hit1702))
    (@hit4458))
    (@hit13525))
    1 (by decide +kernel))
    (@hit17118))
    (@hit11808))
    (@hit17528))
    (@hit10800))
    (@hit14075))
    (@hit11822))
    (@hit1777))
    (@hit17785))
    (@hit8021))
    1 (by decide +kernel))

end N16.Graph.Fan
