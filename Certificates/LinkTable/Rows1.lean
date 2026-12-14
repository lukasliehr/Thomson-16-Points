module
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-! # Verified projections of the eligible complete stars -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.LinkTable

theorem row_1_0 : verify t1 4 587 11 false = true := by decide +kernel
theorem row_1_1 : verify t1 4 591 10 false = true := by decide +kernel
theorem row_1_2 : verify t1 4 843 10 false = true := by decide +kernel
theorem row_1_3 : verify t1 4 859 9 true = true := by decide +kernel
theorem row_1_5 : verify t1 5 17515 13 false = true := by decide +kernel
theorem row_1_6 : verify t1 5 25679 12 false = true := by decide +kernel
theorem row_1_7 : verify t1 5 25931 12 false = true := by decide +kernel
theorem row_1_8 : verify t1 5 25947 11 false = true := by decide +kernel
theorem row_1_9 : verify t1 5 25951 10 false = true := by decide +kernel
theorem row_1_10 : verify t1 6 1614927 14 false = true := by decide +kernel
theorem row_1_11 : verify t1 6 1615179 14 false = true := by decide +kernel
theorem row_1_12 : verify t1 6 1615195 13 false = true := by decide +kernel
theorem row_1_13 : verify t1 6 1615199 12 false = true := by decide +kernel
theorem row_1_14 : verify t1 6 826443 14 false = true := by decide +kernel

end N16.Graph.LinkTable
