module
public import Certificates.Estimates.Crossing.Regions
public import Certificates.Estimates.Crossing.Formula
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Estimates.Crossing.BoxSSD
open N16.Triples

theorem valid : ready W D SSD = true := by decide +kernel
end N16.Estimates.Crossing.BoxSSD
