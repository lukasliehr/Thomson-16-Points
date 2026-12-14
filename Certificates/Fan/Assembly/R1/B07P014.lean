module
public import Certificates.Fan.Long.L16807
public import Certificates.Fan.Short.S0063
public import Certificates.Fan.Short.S0099
public import Certificates.Fan.Short.S0130
public import Certificates.Fan.Short.S0142
public import Certificates.Fan.Short.S0177
public import Certificates.Fan.Short.S0178
public import Certificates.Fan.Short.S0207
public import Certificates.Fan.Short.S0241
public import Certificates.Fan.Short.S0315
public import Certificates.Fan.Short.S0331
public import Certificates.Fan.Short.S0341
public import Certificates.Fan.Short.S0361
public import Certificates.Fan.Short.S0371
public import Certificates.Fan.Short.S0412
public import Certificates.Fan.Short.S0470
public import Certificates.Fan.Short.S0479
public import Certificates.Fan.Short.S0488
public import Certificates.Fan.Short.S0498
public import Certificates.Fan.Short.S0551
public import Certificates.Fan.Short.S0574
public import Certificates.Fan.Short.S0626
public import Certificates.Graph.Prefix11.R1
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_1_7_1792 : segment 1 R1.b7 1792 1920 :=
  (segment.push (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 1 R1.b7 1792)
    90 (by decide +kernel))
    (@hit20052))
    (@hit3192))
    (@hit11560))
    (@hit18389))
    1 (by decide +kernel))
    (@hit2020))
    (@hit10088))
    (@hit7724))
    (@hit15063))
    (@hit11872))
    1 (by decide +kernel))
    (@hit5670))
    (@hit6627))
    (@hit15340))
    12 (by decide +kernel))
    (@hit4163))
    (@hit10603))
    1 (by decide +kernel))
    (@hit5724))
    (@hit17634))
    1 (by decide +kernel))
    (@hit16807))
    (@hit15940))
    (@hit4551))
    (@hit10927))
    (@hit15636))
    (@hit13204))

end N16.Graph.Fan
