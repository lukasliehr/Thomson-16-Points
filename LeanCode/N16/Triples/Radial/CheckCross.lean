module
public import N16.Triples.Radial.Kernel
public import Certificates.Estimates.Crossing.Parameters

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
open N16.Triples

namespace N16.Estimates.Crossing
theorem checkSA : Radial.test rSA rSA .edge = true := by decide +kernel
theorem checkDA : Radial.test rDA rDA .edge = true := by decide +kernel
theorem checkXA : Radial.test rXA rXB .free = true := by decide +kernel
theorem checkXB : Radial.test rXB rXA .free = true := by decide +kernel
theorem checkYB : Radial.test rYB rYB .free = true := by decide +kernel
end N16.Estimates.Crossing
