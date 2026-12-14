module
public import Certificates.Graph.Tail.Group00
public import Certificates.Graph.Tail.Group01
public import Certificates.Graph.Tail.Group02
public import Certificates.Graph.Tail.Group03
public import Certificates.Graph.Tail.Group04
public import Certificates.Graph.Tail.Group05
public import Certificates.Graph.Tail.Group06
public import Certificates.Graph.Tail.Group07
public import Certificates.Graph.Tail.Group08
public import Certificates.Graph.Tail.Group09
public import Certificates.Graph.Tail.Group10
public import Certificates.Graph.Tail.Group11
public import Certificates.Graph.Tail.Group12
public import Certificates.Graph.Tail.Group13
public import Certificates.Graph.Tail.Group14
public import Certificates.Graph.Tail.Group15
public import Certificates.Graph.Tail.Group16
public import Certificates.Graph.Tail.Group17
public import Certificates.Graph.Tail.Group18
public import Certificates.Graph.Tail.Group19
public import Certificates.Graph.Tail.Group20
public import Certificates.Graph.Tail.Group21
public import Certificates.Graph.Tail.Group22
public import Certificates.Graph.Tail.Group23
public import Certificates.Graph.Tail.Group24
public import Certificates.Graph.Tail.Group25
public import Certificates.Graph.Tail.Group26
public import Certificates.Graph.Tail.Group27
public import Certificates.Graph.Tail.Group28
public import Certificates.Graph.Tail.Group29
public import Certificates.Graph.Tail.Group30
public import Certificates.Graph.Tail.Group31
public import Certificates.Graph.Tail.Group32
public import Certificates.Graph.Tail.Group33
public import Certificates.Graph.Tail.Group34
public import Certificates.Graph.Tail.Group35
public import Certificates.Graph.Tail.Group36
public import Certificates.Graph.Tail.Group37
public import Certificates.Graph.Tail.Group38
public import Certificates.Graph.Tail.Group39
public import Certificates.Graph.Tail.Group40
public import Certificates.Graph.Tail.Group41
public import Certificates.Graph.Tail.Group42
public import Certificates.Graph.Tail.Group43
public import Certificates.Graph.Tail.Group44
public import Certificates.Graph.Tail.Group45
public import Certificates.Graph.Tail.Group46
public import Certificates.Graph.Tail.Group47
public import Certificates.Graph.Tail.Group48
public import Certificates.Graph.Tail.Group49
public import Certificates.Graph.Tail.Group50
public import Certificates.Graph.Tail.Group51
public import Certificates.Graph.Tail.Group52
public import Certificates.Graph.Tail.Group53
public import Certificates.Graph.Tail.Group54
public import Certificates.Graph.Tail.Group55
public import Certificates.Graph.Tail.Group56
public import Certificates.Graph.Tail.Group57
public import Certificates.Graph.Tail.Group58
public import Certificates.Graph.Tail.Group59
public import Certificates.Graph.Tail.Group60

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
@[expose] public section

namespace N16.Graph.Tail

theorem blockers_valid {X : Family} (hx : Minimum X) (hq : ¬ Realizes X clique4) :
    Valid (contacts X) [] blockers :=
  (merge_valid 3841
    (merge_valid 1921
    (merge_valid 897
    (merge_valid 385
    (merge_valid 129
    (checked0 hx)
    (merge_valid 257
    (checked1 hx)
    (checked2 hx)))
    (merge_valid 641
    (merge_valid 513
    (checked3 hx)
    (checked4 hx))
    (merge_valid 769
    (checked5 hx)
    (checked6 hx))))
    (merge_valid 1409
    (merge_valid 1153
    (merge_valid 1025
    (checked7 hx)
    (checked8 hx))
    (merge_valid 1281
    (checked9 hx)
    (checked10 hx)))
    (merge_valid 1665
    (merge_valid 1537
    (checked11 hx)
    (checked12 hx))
    (merge_valid 1793
    (checked13 hx)
    (checked14 hx)))))
    (merge_valid 2817
    (merge_valid 2305
    (merge_valid 2049
    (checked15 hx)
    (merge_valid 2177
    (checked16 hx)
    (checked17 hx)))
    (merge_valid 2561
    (merge_valid 2433
    (checked18 hx)
    (checked19 hx))
    (merge_valid 2689
    (checked20 hx)
    (checked21 hx))))
    (merge_valid 3329
    (merge_valid 3073
    (merge_valid 2945
    (checked22 hx)
    (checked23 hx))
    (merge_valid 3201
    (checked24 hx)
    (checked25 hx)))
    (merge_valid 3585
    (merge_valid 3457
    (checked26 hx)
    (checked27 hx))
    (merge_valid 3713
    (checked28 hx)
    (checked29 hx))))))
    (merge_valid 5761
    (merge_valid 4737
    (merge_valid 4225
    (merge_valid 3969
    (checked30 hx)
    (merge_valid 4097
    (checked31 hx)
    (checked32 hx)))
    (merge_valid 4481
    (merge_valid 4353
    (checked33 hx)
    (checked34 hx))
    (merge_valid 4609
    (checked35 hx)
    (checked36 hx))))
    (merge_valid 5249
    (merge_valid 4993
    (merge_valid 4865
    (checked37 hx)
    (checked38 hx))
    (merge_valid 5121
    (checked39 hx)
    (checked40 hx)))
    (merge_valid 5505
    (merge_valid 5377
    (checked41 hx)
    (checked42 hx))
    (merge_valid 5633
    (checked43 hx)
    (checked44 hx)))))
    (merge_valid 6785
    (merge_valid 6273
    (merge_valid 6017
    (merge_valid 5889
    (checked45 hx)
    (checked46 hx))
    (merge_valid 6145
    (checked47 hx)
    (checked48 hx)))
    (merge_valid 6529
    (merge_valid 6401
    (checked49 hx)
    (checked50 hx))
    (merge_valid 6657
    (checked51 hx)
    (checked52 hx))))
    (merge_valid 7297
    (merge_valid 7041
    (merge_valid 6913
    (checked53 hx)
    (checked54 hx))
    (merge_valid 7169
    (checked55 hx)
    (checked56 hx)))
    (merge_valid 7553
    (merge_valid 7425
    (checked57 hx)
    (checked58 hx))
    (merge_valid 7681
    (checked59 hx)
    (checked60 hx hq)))))))

theorem complete_valid {X : Family} (hx : Minimum X) (hq : ¬ Realizes X clique4) :
    Valid (contacts X) extended complete := by
  intro i
  unfold complete
  cases h : Nat.blt i 8192 with
  | true => exact (blockers_valid hx hq).lift extended i
  | false =>
    rw [cond_false]
    cases Nat.blt i 61982 with
    | true =>
      rw [cond_true]
      exact direct_safe (cs := chunks) (catalogue := extended) (fun _ hk => List.mem_append.mpr (Or.inl hk)) _
    | false =>
      rw [cond_false]
      exact direct_safe (cs := extraChunks) (catalogue := extended) (fun _ hk => List.mem_append.mpr (Or.inr hk)) _

#print axioms blockers_valid
#print axioms complete_valid
end N16.Graph.Tail
