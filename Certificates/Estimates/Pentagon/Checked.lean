module
public import N16.Triples.Statistics
public import Certificates.Estimates.Pentagon.Identity0
public import Certificates.Estimates.Pentagon.Identity1
public import Certificates.Estimates.Pentagon.Identity2
public import Certificates.Estimates.Pentagon.Identity3

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Estimates.Pentagon
open N16.Triples

theorem checked : s.Checked false := by
  constructor
  · apply Statistics.line_of_check
    intro x y z hx hy hz hd
    exact ready_nonneg Box0.valid (fun h => Box0.positive h hx hy hz hd)
  · apply Statistics.line_of_check
    intro x y z hx hy hz hd
    exact ready_nonneg Box1.valid (fun h => Box1.positive h hx hy hz hd)
  · apply Statistics.line_of_check
    intro x y z hx hy hz hd
    exact ready_nonneg Box2.valid (fun h => Box2.positive h hx hy hz hd)
  · apply Statistics.line_of_check
    intro x y z hx hy hz hd
    exact ready_nonneg Box3.valid (fun h => Box3.positive h hx hy hz hd)

#print axioms checked
end N16.Estimates.Pentagon
