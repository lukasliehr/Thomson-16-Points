module
public import Certificates.Estimates.First.Regions
public import Certificates.Estimates.First.Parameters
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Estimates.First.Box1
open N16.Triples

theorem valid : ready W D (s.residual true 1) = true := by decide +kernel
end N16.Estimates.First.Box1
