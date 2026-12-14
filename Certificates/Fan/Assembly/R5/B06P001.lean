module
public import Certificates.Fan.Long.L04796
public import Certificates.Fan.Long.L05627
public import Certificates.Fan.Short.S0012
public import Certificates.Fan.Short.S0013
public import Certificates.Fan.Short.S0040
public import Certificates.Fan.Short.S0051
public import Certificates.Fan.Short.S0054
public import Certificates.Fan.Short.S0060
public import Certificates.Fan.Short.S0074
public import Certificates.Fan.Short.S0096
public import Certificates.Fan.Short.S0104
public import Certificates.Fan.Short.S0115
public import Certificates.Fan.Short.S0119
public import Certificates.Fan.Short.S0159
public import Certificates.Fan.Short.S0171
public import Certificates.Fan.Short.S0205
public import Certificates.Fan.Short.S0208
public import Certificates.Fan.Short.S0255
public import Certificates.Fan.Short.S0313
public import Certificates.Fan.Short.S0321
public import Certificates.Fan.Short.S0332
public import Certificates.Fan.Short.S0350
public import Certificates.Fan.Short.S0370
public import Certificates.Fan.Short.S0372
public import Certificates.Fan.Short.S0382
public import Certificates.Fan.Short.S0405
public import Certificates.Fan.Short.S0414
public import Certificates.Fan.Short.S0433
public import Certificates.Fan.Short.S0442
public import Certificates.Fan.Short.S0490
public import Certificates.Fan.Short.S0537
public import Certificates.Fan.Short.S0564
public import Certificates.Fan.Short.S0580
public import Certificates.Fan.Short.S0620
public import Certificates.Fan.Short.S0623
public import Certificates.Graph.Prefix11.R5
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem row_5_6_128 : segment 5 R5.b6 128 228 :=
  (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.push (segment.push (segment.push (segment.push (segment.omitSmall (segment.empty 5 R5.b6 128)
    17 (by decide +kernel))
    (@hit4796))
    (@hit13251))
    (@hit12966))
    (@hit1297))
    1 (by decide +kernel))
    (@hit1950))
    (@hit5627))
    (@hit1632))
    (@hit19861))
    (@hit13866))
    1 (by decide +kernel))
    (@hit17212))
    (@hit431))
    (@hit15709))
    (@hit6673))
    (@hit10634))
    3 (by decide +kernel))
    (@hit5473))
    (@hit8185))
    (@hit10288))
    1 (by decide +kernel))
    (@hit11935))
    (@hit3696))
    (@hit1729))
    1 (by decide +kernel))
    (@hit3829))
    (@hit11209))
    (@hit18580))
    3 (by decide +kernel))
    (@hit5111))
    (@hit12239))
    (@hit10021))
    (@hit11845))
    1 (by decide +kernel))
    (@hit18050))
    (@hit6587))
    (@hit19959))
    (@hit2398))
    1 (by decide +kernel))
    (@hit402))
    (@hit14146))
    (@hit3075))
    (@hit3353))
    36 (by decide +kernel))

end N16.Graph.Fan
