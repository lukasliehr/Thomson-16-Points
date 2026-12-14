module
public import Certificates.Fan.Assembly.R0.B00P000
public import Certificates.Fan.Assembly.R0.B01P000
public import Certificates.Fan.Assembly.R0.B02P000
public import Certificates.Fan.Assembly.R0.B03P000
public import Certificates.Fan.Assembly.R0.B04P000
public import Certificates.Fan.Assembly.R0.B05P000
public import Certificates.Fan.Assembly.R0.B06P000
public import Certificates.Fan.Assembly.R0.B06P001
public import Certificates.Fan.Assembly.R0.B07P000
public import Certificates.Fan.Assembly.R0.B07P001
public import Certificates.Fan.Assembly.R0.B07P002
public import Certificates.Fan.Assembly.R0.B08P000
public import Certificates.Fan.Assembly.R0.B08P001
public import Certificates.Fan.Assembly.R0.B08P002
public import Certificates.Fan.Assembly.R0.B08P003
public import Certificates.Fan.Assembly.R0.B09P000
public import Certificates.Fan.Assembly.R0.B09P001
public import Certificates.Graph.Prefix11.R0
public import N16.Graph.Fan.Census

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

theorem finished0 : Complete 0 R0.layers := by
  unfold Complete R0.layers
  simp only [List.forall_mem_cons]
  exact ⟨(segment.all row_0_0_0),
    (segment.all row_0_1_0),
    (segment.all row_0_2_0),
    (segment.all row_0_3_0),
    (segment.all row_0_4_0),
    (segment.all row_0_5_0),
    (segment.all (segment.join row_0_6_0
    row_0_6_128)),
    (segment.all (segment.join row_0_7_0
    (segment.join row_0_7_128
    row_0_7_256))),
    (segment.all (segment.join (segment.join row_0_8_0
    row_0_8_128)
    (segment.join row_0_8_256
    row_0_8_384))),
    (segment.all (segment.join row_0_9_0
    row_0_9_128)), (by simp)⟩

#print axioms finished0

end N16.Graph.Fan
