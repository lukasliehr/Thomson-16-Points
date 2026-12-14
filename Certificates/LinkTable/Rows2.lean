module
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-! # Verified projections of the eligible complete stars -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.LinkTable

theorem row_2_0 : verify t2 4 587 11 false = true := by decide +kernel
theorem row_2_1 : verify t2 4 591 10 true = true := by decide +kernel
theorem row_2_2 : verify t2 4 843 10 false = true := by decide +kernel
theorem row_2_5 : verify t2 5 17515 13 false = true := by decide +kernel
theorem row_2_6 : verify t2 5 25679 12 false = true := by decide +kernel
theorem row_2_7 : verify t2 5 25931 12 false = true := by decide +kernel
theorem row_2_8 : verify t2 5 25947 11 false = true := by decide +kernel
theorem row_2_9 : verify t2 5 25951 10 false = true := by decide +kernel
theorem row_2_10 : verify t2 6 1614927 14 false = true := by decide +kernel
theorem row_2_11 : verify t2 6 1615179 14 false = true := by decide +kernel
theorem row_2_12 : verify t2 6 1615195 13 false = true := by decide +kernel
theorem row_2_13 : verify t2 6 1615199 12 false = true := by decide +kernel
theorem row_2_14 : verify t2 6 826443 14 false = true := by decide +kernel

end N16.Graph.LinkTable
