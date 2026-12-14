module
public import Certificates.Fan.Assembly.R5.B00P000
public import Certificates.Fan.Assembly.R5.B01P000
public import Certificates.Fan.Assembly.R5.B02P000
public import Certificates.Fan.Assembly.R5.B03P000
public import Certificates.Fan.Assembly.R5.B04P000
public import Certificates.Fan.Assembly.R5.B05P000
public import Certificates.Fan.Assembly.R5.B05P001
public import Certificates.Fan.Assembly.R5.B06P000
public import Certificates.Fan.Assembly.R5.B06P001
public import Certificates.Fan.Assembly.R5.B07P000
public import Certificates.Fan.Assembly.R5.B07P001
public import Certificates.Fan.Assembly.R5.B07P002
public import Certificates.Fan.Assembly.R5.B07P003
public import Certificates.Fan.Assembly.R5.B07P004
public import Certificates.Fan.Assembly.R5.B08P000
public import Certificates.Fan.Assembly.R5.B08P001
public import Certificates.Graph.Prefix11.R5
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem finished5 : Complete 5 R5.layers := by
  unfold Complete R5.layers
  simp only [List.forall_mem_cons]
  exact ⟨(segment.all row_5_0_0),
    (segment.all row_5_1_0),
    (segment.all row_5_2_0),
    (segment.all row_5_3_0),
    (segment.all row_5_4_0),
    (segment.all (segment.join row_5_5_0
    row_5_5_128)),
    (segment.all (segment.join row_5_6_0
    row_5_6_128)),
    (segment.all (segment.join (segment.join row_5_7_0
    row_5_7_128)
    (segment.join row_5_7_256
    (segment.join row_5_7_384
    row_5_7_512)))),
    (segment.all (segment.join row_5_8_0
    row_5_8_128)), (by simp)⟩

#print axioms finished5

end N16.Graph.Fan
