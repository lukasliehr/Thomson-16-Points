module
public import Certificates.Graph.Prefix9.Main
public import Certificates.Cones.All
public import N16.Zonal.Geometry
public import Certificates.Patches.Prefix9.Root0
public import Certificates.Patches.Prefix9.Root1
public import Certificates.Patches.Prefix9.Root2
public import Certificates.Patches.Prefix9.Root3
public import Certificates.Patches.Prefix9.Root4
public import Certificates.Patches.Prefix9.Root5
public import Certificates.Patches.Prefix9.Root6
public import Certificates.Patches.Prefix9.Root7
public import Certificates.Patches.Prefix9.Root8
public import Certificates.Patches.Prefix9.Root9

set_option maxHeartbeats 0
@[expose] public section
namespace N16.Graph.Prefix9

theorem verified {x : Family} (hx : Minimum x) : Inputs x :=
  ⟨(R0.accounted hx).premises,
    (R1.accounted hx).premises,
    (R2.accounted hx).premises,
    (R3.accounted hx).premises,
    (R4.accounted hx).premises,
    (R5.accounted hx).premises,
    (R6.accounted hx).premises,
    (R7.accounted hx).premises,
    (R8.accounted hx).premises,
    (R9.accounted hx).premises⟩

theorem reaches {x : Family} (hx : Minimum x)
    (hq : ¬ Realizes x clique4)
    (hl : ∀ i, 4 ≤ degree x i) (hu : ∀ i, degree x i ≤ 6)
    (hs : ∑ v, degree x v ≤ 84) : Reached x :=
  coverage ⟨hx.1.1,fun i j ne => (hx.cap i j ne).le,hq,hl,hu⟩ hs hx.avoidsCones (verified hx)

#print axioms verified
#print axioms reaches
end N16.Graph.Prefix9
