module
public import Certificates.Fan.Assembly.R2.B00P000
public import Certificates.Fan.Assembly.R2.B01P000
public import Certificates.Fan.Assembly.R2.B02P000
public import Certificates.Fan.Assembly.R2.B03P000
public import Certificates.Fan.Assembly.R2.B04P000
public import Certificates.Fan.Assembly.R2.B05P000
public import Certificates.Fan.Assembly.R2.B06P000
public import Certificates.Fan.Assembly.R2.B07P000
public import Certificates.Fan.Assembly.R2.B07P001
public import Certificates.Fan.Assembly.R2.B08P000
public import Certificates.Fan.Assembly.R2.B08P001
public import Certificates.Fan.Assembly.R2.B08P002
public import Certificates.Fan.Assembly.R2.B08P003
public import Certificates.Fan.Assembly.R2.B08P004
public import Certificates.Fan.Assembly.R2.B08P005
public import Certificates.Fan.Assembly.R2.B08P006
public import Certificates.Fan.Assembly.R2.B09P000
public import Certificates.Fan.Assembly.R2.B09P001
public import Certificates.Fan.Assembly.R2.B09P002
public import Certificates.Fan.Assembly.R2.B10P000
public import Certificates.Graph.Prefix11.R2
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem finished2 : Complete 2 R2.layers := by
  unfold Complete R2.layers
  simp only [List.forall_mem_cons]
  exact ⟨(segment.all row_2_0_0),
    (segment.all row_2_1_0),
    (segment.all row_2_2_0),
    (segment.all row_2_3_0),
    (segment.all row_2_4_0),
    (segment.all row_2_5_0),
    (segment.all row_2_6_0),
    (segment.all (segment.join row_2_7_0
    row_2_7_128)),
    (segment.all (segment.join (segment.join row_2_8_0
    (segment.join row_2_8_128
    row_2_8_256))
    (segment.join (segment.join row_2_8_384
    row_2_8_512)
    (segment.join row_2_8_640
    row_2_8_768)))),
    (segment.all (segment.join row_2_9_0
    (segment.join row_2_9_128
    row_2_9_256))),
    (segment.all row_2_10_0), (by simp)⟩

#print axioms finished2

end N16.Graph.Fan
