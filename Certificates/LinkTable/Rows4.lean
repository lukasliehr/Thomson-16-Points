module
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-! # Verified projections of the eligible complete stars -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.LinkTable

theorem row_4_0 : verify t4 4 587 11 true = true := by decide +kernel
theorem row_4_5 : verify t4 5 17515 13 false = true := by decide +kernel
theorem row_4_6 : verify t4 5 25679 12 false = true := by decide +kernel
theorem row_4_7 : verify t4 5 25931 12 false = true := by decide +kernel
theorem row_4_8 : verify t4 5 25947 11 false = true := by decide +kernel
theorem row_4_9 : verify t4 5 25951 10 false = true := by decide +kernel
theorem row_4_10 : verify t4 6 1614927 14 false = true := by decide +kernel
theorem row_4_11 : verify t4 6 1615179 14 false = true := by decide +kernel
theorem row_4_12 : verify t4 6 1615195 13 false = true := by decide +kernel
theorem row_4_13 : verify t4 6 1615199 12 false = true := by decide +kernel
theorem row_4_14 : verify t4 6 826443 14 false = true := by decide +kernel

end N16.Graph.LinkTable
