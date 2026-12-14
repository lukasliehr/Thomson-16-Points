module
public import Certificates.Fan.Assembly.Root0
public import Certificates.Fan.Assembly.Root1
public import Certificates.Fan.Assembly.Root2
public import Certificates.Fan.Assembly.Root3
public import Certificates.Fan.Assembly.Root5
public import Certificates.Fan.Conclusion

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.Fan
open Prefix11

/-- The five possible extremal links, including all continuations. -/
theorem census : Census :=
  ⟨finished0,finished1,finished2,finished3,finished5⟩

/-- Every global minimum has a representative in the checked catalogue. -/
theorem covered : Enumerates extended := enumeration census

/-- The full Thomson theorem for sixteen points. -/
theorem thomson16 : Thomson16 := solution census

/-- info: 'N16.Graph.Fan.thomson16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomson16

end N16.Graph.Fan
