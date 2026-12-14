module
public import Certificates.Patches.Final.Section00
public import Certificates.Patches.Final.Section01
public import Certificates.Patches.Final.Section02
public import Certificates.Patches.Final.Section03
public import Certificates.Patches.Final.Section04
public import Certificates.Patches.Final.Section05
public import Certificates.Patches.Final.Section06
public import Certificates.Patches.Final.Section07
public import Certificates.Patches.Final.Section08
public import Certificates.Patches.Final.Section09
public import Certificates.Patches.Final.Section10
public import Certificates.Patches.Final.Section11
public import Certificates.Patches.Final.Section12
public import Certificates.Patches.Final.Section13
public import Certificates.Patches.Final.Section14
public import Certificates.Patches.Final.Section15
public import Certificates.Patches.Final.Section16
public import Certificates.Patches.Final.Section17
public import Certificates.Patches.Final.Section18
public import Certificates.Patches.Final.Section19
public import Certificates.Patches.Final.Section20
public import Certificates.Patches.Final.Section21
public import Certificates.Patches.Final.Section22
public import Certificates.Patches.Final.Section23
public import Certificates.Patches.Final.Section24
public import Certificates.Patches.Final.Section25
public import Certificates.Patches.Final.Section26
public import Certificates.Patches.Final.Section27
public import Certificates.Patches.Final.Section28
public import Certificates.Patches.Final.Section29
public import Certificates.Patches.Final.Section30
public import Certificates.Patches.Final.Section31
public import Certificates.Patches.Final.Section32
public import Certificates.Patches.Final.Section33
public import Certificates.Patches.Final.Section34
public import Certificates.Patches.Final.Section35
public import Certificates.Patches.Final.Section36
public import Certificates.Patches.Final.Section37
public import Certificates.Patches.Final.Section38
public import Certificates.Patches.Final.Section39
public import Certificates.Patches.Final.Section40
public import Certificates.Patches.Final.Section41
public import Certificates.Patches.Final.Section42
public import Certificates.Patches.Final.Section43
public import Certificates.Patches.Final.Section44
public import Certificates.Patches.Final.Section45
public import Certificates.Patches.Final.Section46
public import Certificates.Patches.Final.Section47
public import Certificates.Patches.Final.Section48
public import Certificates.Patches.Final.Section49
public import Certificates.Patches.Final.Section50
public import Certificates.Patches.Final.Section51
public import Certificates.Patches.Final.Section52
public import Certificates.Patches.Final.Section53
public import Certificates.Patches.Final.Section54
public import Certificates.Patches.Final.Section55
public import Certificates.Patches.Final.Section56
public import Certificates.Patches.Final.Section57
public import Certificates.Patches.Final.Section58
public import Certificates.Patches.Final.Section59
public import Certificates.Patches.Final.Section60
public import Certificates.Patches.Final.Section61
public import Certificates.Patches.Final.Section62
public import Certificates.Patches.Final.Section63
public import Certificates.Patches.Final.Section64
public import Certificates.Patches.Final.Section65
public import Certificates.Patches.Final.Section66
public import Certificates.Patches.Final.Section67
public import Certificates.Patches.Final.Section68
public import Certificates.Patches.Final.Section69
public import Certificates.Patches.Final.Section70
public import Certificates.Patches.Final.Section71
public import Certificates.Patches.Final.Section72
public import Certificates.Patches.Final.Section73
public import Certificates.Patches.Final.Section74
public import Certificates.Patches.Final.Section75

/-! # Energy exclusions used in the five-label extension -/
set_option maxHeartbeats 0
@[expose] public section
namespace N16.Graph.Blockers

private theorem join {x : Family} {a b : List Patch} (ha : Avoids x a) (hb : Avoids x b) :
    Avoids x (a ++ b) := by
  intro P hp
  exact (List.mem_append.mp hp).elim (ha P) (hb P)

def all : List Patch :=
  ((((((s0 ++ s1) ++ (s2 ++ s3)) ++ ((s4 ++ s5) ++ (s6 ++ (s7 ++ s8)))) ++ (((s9 ++ s10) ++ (s11 ++ (s12 ++ s13))) ++ ((s14 ++ s15) ++ (s16 ++ (s17 ++ s18))))) ++ ((((s19 ++ s20) ++ (s21 ++ s22)) ++ ((s23 ++ s24) ++ (s25 ++ (s26 ++ s27)))) ++ (((s28 ++ s29) ++ (s30 ++ (s31 ++ s32))) ++ ((s33 ++ s34) ++ (s35 ++ (s36 ++ s37)))))) ++ (((((s38 ++ s39) ++ (s40 ++ s41)) ++ ((s42 ++ s43) ++ (s44 ++ (s45 ++ s46)))) ++ (((s47 ++ s48) ++ (s49 ++ (s50 ++ s51))) ++ ((s52 ++ s53) ++ (s54 ++ (s55 ++ s56))))) ++ ((((s57 ++ s58) ++ (s59 ++ s60)) ++ ((s61 ++ s62) ++ (s63 ++ (s64 ++ s65)))) ++ (((s66 ++ s67) ++ (s68 ++ (s69 ++ s70))) ++ ((s71 ++ s72) ++ (s73 ++ (s74 ++ s75)))))))

theorem avoided {x : Family} (hx : Minimum x) : Avoids x all :=
  (join (join (join (join (join (join (clear0 hx)
    (clear1 hx))
    (join (clear2 hx)
    (clear3 hx)))
    (join (join (clear4 hx)
    (clear5 hx))
    (join (clear6 hx)
    (join (clear7 hx)
    (clear8 hx)))))
    (join (join (join (clear9 hx)
    (clear10 hx))
    (join (clear11 hx)
    (join (clear12 hx)
    (clear13 hx))))
    (join (join (clear14 hx)
    (clear15 hx))
    (join (clear16 hx)
    (join (clear17 hx)
    (clear18 hx))))))
    (join (join (join (join (clear19 hx)
    (clear20 hx))
    (join (clear21 hx)
    (clear22 hx)))
    (join (join (clear23 hx)
    (clear24 hx))
    (join (clear25 hx)
    (join (clear26 hx)
    (clear27 hx)))))
    (join (join (join (clear28 hx)
    (clear29 hx))
    (join (clear30 hx)
    (join (clear31 hx)
    (clear32 hx))))
    (join (join (clear33 hx)
    (clear34 hx))
    (join (clear35 hx)
    (join (clear36 hx)
    (clear37 hx)))))))
    (join (join (join (join (join (clear38 hx)
    (clear39 hx))
    (join (clear40 hx)
    (clear41 hx)))
    (join (join (clear42 hx)
    (clear43 hx))
    (join (clear44 hx)
    (join (clear45 hx)
    (clear46 hx)))))
    (join (join (join (clear47 hx)
    (clear48 hx))
    (join (clear49 hx)
    (join (clear50 hx)
    (clear51 hx))))
    (join (join (clear52 hx)
    (clear53 hx))
    (join (clear54 hx)
    (join (clear55 hx)
    (clear56 hx))))))
    (join (join (join (join (clear57 hx)
    (clear58 hx))
    (join (clear59 hx)
    (clear60 hx)))
    (join (join (clear61 hx)
    (clear62 hx))
    (join (clear63 hx)
    (join (clear64 hx)
    (clear65 hx)))))
    (join (join (join (clear66 hx)
    (clear67 hx))
    (join (clear68 hx)
    (join (clear69 hx)
    (clear70 hx))))
    (join (join (clear71 hx)
    (clear72 hx))
    (join (clear73 hx)
    (join (clear74 hx)
    (clear75 hx))))))))

#print axioms avoided
end N16.Graph.Blockers
