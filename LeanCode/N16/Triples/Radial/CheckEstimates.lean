module
public import N16.Triples.Radial.Kernel
public import Certificates.Estimates.Quad.Parameters
public import Certificates.Estimates.First.Parameters
public import Certificates.Estimates.Second.Parameters
public import Certificates.Estimates.Edges.Parameters
public import Certificates.Estimates.Excess.Parameters
public import Certificates.Estimates.Pentagon.Parameters

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
open N16.Triples

namespace N16.Estimates.Quad
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .tight = true := by decide +kernel
end N16.Estimates.Quad

namespace N16.Estimates.First
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .tight = true := by decide +kernel
end N16.Estimates.First

namespace N16.Estimates.Second
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .tight = true := by decide +kernel
end N16.Estimates.Second

namespace N16.Estimates.Edges
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .edge = true := by decide +kernel
end N16.Estimates.Edges

namespace N16.Estimates.Excess
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .edge = true := by decide +kernel
end N16.Estimates.Excess

namespace N16.Estimates.Pentagon
theorem check0 : Radial.test (s.radial 0) (s.radial 0) .far = true := by decide +kernel
theorem check1 : Radial.test (s.radial 1) (s.radial 1) .edge = true := by decide +kernel
end N16.Estimates.Pentagon
