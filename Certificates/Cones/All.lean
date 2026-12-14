module
public import Certificates.Graph.Cones
public import Certificates.Cones.Proofs.Cone00
public import Certificates.Cones.Proofs.Cone01
public import Certificates.Cones.Proofs.Cone02
public import Certificates.Cones.Proofs.Cone03
public import Certificates.Cones.Proofs.Cone04
public import Certificates.Cones.Proofs.Cone05
public import Certificates.Cones.Proofs.Cone06
public import Certificates.Cones.Proofs.Cone07
public import Certificates.Cones.Proofs.Cone08
public import Certificates.Cones.Proofs.Cone09
public import Certificates.Cones.Proofs.Cone10
public import Certificates.Cones.Proofs.Cone11
public import Certificates.Cones.Proofs.Cone12
public import Certificates.Cones.Proofs.Cone13
public import Certificates.Cones.Proofs.Cone14
public import Certificates.Cones.Proofs.Cone15
public import Certificates.Cones.Proofs.Cone16
public import Certificates.Cones.Proofs.Cone17
public import Certificates.Cones.Proofs.Cone18
public import Certificates.Cones.Proofs.Cone19
public import Certificates.Cones.Proofs.Cone20
public import Certificates.Cones.Proofs.Cone21
public import Certificates.Cones.Proofs.Cone22
public import Certificates.Cones.Proofs.Cone23
public import Certificates.Cones.Proofs.Cone24
public import Certificates.Cones.Proofs.Cone25
public import Certificates.Cones.Proofs.Cone26
public import Certificates.Cones.Proofs.Cone27
public import Certificates.Cones.Proofs.Cone28
public import Certificates.Cones.Proofs.Cone29
public import Certificates.Cones.Proofs.Cone30
public import Certificates.Cones.Proofs.Cone31
public import Certificates.Cones.Proofs.Cone32
public import Certificates.Cones.Proofs.Cone33
public import Certificates.Cones.Proofs.Cone34
public import Certificates.Cones.Proofs.Cone35
public import Certificates.Cones.Proofs.Cone36
public import Certificates.Cones.Proofs.Cone37
public import Certificates.Cones.Proofs.Cone38
public import Certificates.Cones.Proofs.Cone39
public import Certificates.Cones.Proofs.Cone40
public import Certificates.Cones.Proofs.Cone41

set_option maxHeartbeats 0
@[expose] public section
namespace N16
open Typed Graph

theorem Minimum.avoidsCones {x : Family} (hx : Minimum x) : Avoids x forbiddenCones := by
  unfold Avoids forbiddenCones
  simp only [List.forall_mem_cons]
  exact ⟨Cone00.exclusion hx,
    Cone01.exclusion hx,
    Cone02.exclusion hx,
    Cone03.exclusion hx,
    Cone04.exclusion hx,
    Cone05.exclusion hx,
    Cone06.exclusion hx,
    Cone07.exclusion hx,
    Cone08.exclusion hx,
    Cone09.exclusion hx,
    Cone10.exclusion hx,
    Cone11.exclusion hx,
    Cone12.exclusion hx,
    Cone13.exclusion hx,
    Cone14.exclusion hx,
    Cone15.exclusion hx,
    Cone16.exclusion hx,
    Cone17.exclusion hx,
    Cone18.exclusion hx,
    Cone19.exclusion hx,
    Cone20.exclusion hx,
    Cone21.exclusion hx,
    Cone22.exclusion hx,
    Cone23.exclusion hx,
    Cone24.exclusion hx,
    Cone25.exclusion hx,
    Cone26.exclusion hx,
    Cone27.exclusion hx,
    Cone28.exclusion hx,
    Cone29.exclusion hx,
    Cone30.exclusion hx,
    Cone31.exclusion hx,
    Cone32.exclusion hx,
    Cone33.exclusion hx,
    Cone34.exclusion hx,
    Cone35.exclusion hx,
    Cone36.exclusion hx,
    Cone37.exclusion hx,
    Cone38.exclusion hx,
    Cone39.exclusion hx,
    Cone40.exclusion hx,
    Cone41.exclusion hx, (by simp)⟩

theorem Minimum.cone {x : Family} (hx : Minimum x) (v : Fin 16) :
    Reaches x v completeStars := cone_census hx.avoidsCones v

#print axioms Minimum.cone
end N16
