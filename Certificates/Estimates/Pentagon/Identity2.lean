module
public import Certificates.Estimates.Pentagon.Regions
public import Certificates.Estimates.Pentagon.Parameters
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Estimates.Pentagon.Box2
open N16.Triples

theorem valid : ready W D (s.residual false 2) = true := by decide +kernel
end N16.Estimates.Pentagon.Box2
