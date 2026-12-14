module
public import N16.Graph.LinkTable.Scan
public import Certificates.LinkTable.Data

/-! # Verified projections of the eligible complete stars -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.LinkTable

theorem row_0_0 : verify t0 4 587 11 false = true := by decide +kernel
theorem row_0_1 : verify t0 4 591 10 false = true := by decide +kernel
theorem row_0_2 : verify t0 4 843 10 false = true := by decide +kernel
theorem row_0_3 : verify t0 4 859 9 false = true := by decide +kernel
theorem row_0_4 : verify t0 4 863 8 true = true := by decide +kernel
theorem row_0_5 : verify t0 5 17515 13 false = true := by decide +kernel
theorem row_0_6 : verify t0 5 25679 12 false = true := by decide +kernel
theorem row_0_7 : verify t0 5 25931 12 false = true := by decide +kernel
theorem row_0_8 : verify t0 5 25947 11 false = true := by decide +kernel
theorem row_0_9 : verify t0 5 25951 10 false = true := by decide +kernel
theorem row_0_10 : verify t0 6 1614927 14 false = true := by decide +kernel
theorem row_0_11 : verify t0 6 1615179 14 false = true := by decide +kernel
theorem row_0_12 : verify t0 6 1615195 13 false = true := by decide +kernel
theorem row_0_13 : verify t0 6 1615199 12 false = true := by decide +kernel
theorem row_0_14 : verify t0 6 826443 14 false = true := by decide +kernel

end N16.Graph.LinkTable
