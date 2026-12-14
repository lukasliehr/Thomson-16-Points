module
public import Certificates.Fan.Assembly.R3.B00P000
public import Certificates.Fan.Assembly.R3.B01P000
public import Certificates.Fan.Assembly.R3.B02P000
public import Certificates.Fan.Assembly.R3.B03P000
public import Certificates.Fan.Assembly.R3.B04P000
public import Certificates.Fan.Assembly.R3.B05P000
public import Certificates.Fan.Assembly.R3.B05P001
public import Certificates.Fan.Assembly.R3.B05P002
public import Certificates.Fan.Assembly.R3.B06P000
public import Certificates.Fan.Assembly.R3.B06P001
public import Certificates.Fan.Assembly.R3.B06P002
public import Certificates.Fan.Assembly.R3.B06P003
public import Certificates.Fan.Assembly.R3.B06P004
public import Certificates.Fan.Assembly.R3.B06P005
public import Certificates.Fan.Assembly.R3.B06P006
public import Certificates.Fan.Assembly.R3.B07P000
public import Certificates.Fan.Assembly.R3.B07P001
public import Certificates.Fan.Assembly.R3.B07P002
public import Certificates.Fan.Assembly.R3.B07P003
public import Certificates.Fan.Assembly.R3.B07P004
public import Certificates.Fan.Assembly.R3.B07P005
public import Certificates.Fan.Assembly.R3.B07P006
public import Certificates.Fan.Assembly.R3.B07P007
public import Certificates.Fan.Assembly.R3.B07P008
public import Certificates.Fan.Assembly.R3.B07P009
public import Certificates.Fan.Assembly.R3.B07P010
public import Certificates.Fan.Assembly.R3.B07P011
public import Certificates.Fan.Assembly.R3.B07P012
public import Certificates.Fan.Assembly.R3.B08P000
public import Certificates.Fan.Assembly.R3.B08P001
public import Certificates.Fan.Assembly.R3.B08P002
public import Certificates.Fan.Assembly.R3.B08P003
public import Certificates.Fan.Assembly.R3.B08P004
public import Certificates.Fan.Assembly.R3.B08P005
public import Certificates.Fan.Assembly.R3.B08P006
public import Certificates.Fan.Assembly.R3.B08P007
public import Certificates.Fan.Assembly.R3.B08P008
public import Certificates.Fan.Assembly.R3.B08P009
public import Certificates.Fan.Assembly.R3.B08P010
public import Certificates.Fan.Assembly.R3.B08P011
public import Certificates.Fan.Assembly.R3.B08P012
public import Certificates.Fan.Assembly.R3.B08P013
public import Certificates.Fan.Assembly.R3.B08P014
public import Certificates.Fan.Assembly.R3.B08P015
public import Certificates.Fan.Assembly.R3.B08P016
public import Certificates.Fan.Assembly.R3.B08P017
public import Certificates.Fan.Assembly.R3.B08P018
public import Certificates.Fan.Assembly.R3.B08P019
public import Certificates.Fan.Assembly.R3.B08P020
public import Certificates.Fan.Assembly.R3.B09P000
public import Certificates.Fan.Assembly.R3.B10P000
public import Certificates.Graph.Prefix11.R3
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem finished3 : Complete 3 R3.layers := by
  unfold Complete R3.layers
  simp only [List.forall_mem_cons]
  exact ⟨(segment.all row_3_0_0),
    (segment.all row_3_1_0),
    (segment.all row_3_2_0),
    (segment.all row_3_3_0),
    (segment.all row_3_4_0),
    (segment.all (segment.join row_3_5_0
    (segment.join row_3_5_128
    row_3_5_256))),
    (segment.all (segment.join (segment.join row_3_6_0
    (segment.join row_3_6_128
    row_3_6_256))
    (segment.join (segment.join row_3_6_384
    row_3_6_512)
    (segment.join row_3_6_640
    row_3_6_768)))),
    (segment.all (segment.join (segment.join (segment.join row_3_7_0
    (segment.join row_3_7_128
    row_3_7_256))
    (segment.join row_3_7_384
    (segment.join row_3_7_512
    row_3_7_640)))
    (segment.join (segment.join row_3_7_768
    (segment.join row_3_7_896
    row_3_7_1024))
    (segment.join (segment.join row_3_7_1152
    row_3_7_1280)
    (segment.join row_3_7_1408
    row_3_7_1536))))),
    (segment.all (segment.join (segment.join (segment.join (segment.join row_3_8_0
    row_3_8_128)
    (segment.join row_3_8_256
    (segment.join row_3_8_384
    row_3_8_512)))
    (segment.join (segment.join row_3_8_640
    row_3_8_768)
    (segment.join row_3_8_896
    (segment.join row_3_8_1024
    row_3_8_1152))))
    (segment.join (segment.join (segment.join row_3_8_1280
    row_3_8_1408)
    (segment.join row_3_8_1536
    (segment.join row_3_8_1664
    row_3_8_1792)))
    (segment.join (segment.join row_3_8_1920
    (segment.join row_3_8_2048
    row_3_8_2176))
    (segment.join row_3_8_2304
    (segment.join row_3_8_2432
    row_3_8_2560)))))),
    (segment.all row_3_9_0),
    (segment.all row_3_10_0), (by simp)⟩

#print axioms finished3

end N16.Graph.Fan
