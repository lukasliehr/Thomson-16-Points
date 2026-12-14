module
public import N16.Graph.Sectors.Incidence

/-!
# Intersections of the two pole arcs with a contact segment
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors

theorem hit_arc {r u v : P} (h : det r u v ≠ 0) (x y : P) :
    Intersect r v x y ↔ Coord.hits (frame r u v x) (frame r u v y) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,eq⟩
    have e := congrArg (frame r u v) eq
    rw [frame_mix,frame_pole h,frame_right h,frame_mix] at e
    simp only [mul_zero,mul_one,add_zero,zero_add,Coord.mk.injEq] at e
    refine ⟨c,d,hc,hd,e.2.1.symm,?_,?_⟩
    · rwa [← e.2.2]
    · rwa [← e.1]
  · rintro ⟨p,q,hp,hq,hb,hc,ha⟩
    refine ⟨_,_,p,q,ha,hc,hp,hq,?_⟩
    have e := reconstruct h (p • x + q • y)
    rw [frame_mix] at e
    simpa only [hb,zero_smul,add_zero] using e

def Coord.strict (w : Coord) : Prop := 0 < w.a ∧ 0 < w.b ∧ 0 < w.c

variable {X : Family} {u v x y : V} {r : P}

theorem clear_edge (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (hg : Generic X r) (e : contacts X u v = true) (f : contacts X x y = true) :
    Coord.clear (frame r (X u) (X v) (X x)) (frame r (X u) (X v) (X y)) := by
  intro p q hw ha
  have hn := generic_edge hu ht hg e
  have eq := reconstruct hn (p • X x + q • X y)
  rw [frame_mix] at eq
  simp only [ha,zero_smul,zero_add] at eq
  obtain ⟨hp,hq',hb,hc⟩ := hw
  rcases hb.eq_or_lt with h|hb'
  · rw [← h,zero_smul,zero_add] at eq
    exact (ray_avoid hu ht hg f hp hq' hc eq).elim
  rcases hc.eq_or_lt with h|hc'
  · rw [← h,zero_smul,add_zero] at eq
    exact (ray_avoid hu ht hg f hp hq' hb eq).elim
  rcases meet hu ht hq e f ⟨_,_,p,q,hb',hc',hp,hq',eq⟩ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [frame_left hn,frame_right hn]

theorem arc_law (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (hg : Generic X r) (e : contacts X u v = true) (f : contacts X x y = true) :
    flag (Intersect r (X u) (X x) (X y)) + flag (Intersect r (X v) (X x) (X y)) =
      flag (Coord.next (frame r (X u) (X v) (X x)) (frame r (X u) (X v) (X y))) +
      flag (Coord.next (frame r (X u) (X v) (X y)) (frame r (X u) (X v) (X x))) := by
  have hn := generic_edge hu ht hg e
  have hn' := generic_edge hu ht hg (contacts_rev e)
  rw [add_comm,hit_arc hn,hit_arc hn',frame_flip r (X u) (X v),frame_flip r (X u) (X v)]
  exact Coord.segment (clear_edge hu ht hq hg e f) (frame_det hn (generic_edge hu ht hg f))

theorem off_base (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X)
    (hg : Generic X r) (e : contacts X u v = true)
    (hxu : x ≠ u) (hxv : x ≠ v) {w : Coord}
    (hw : frame r (X u) (X v) (X x) = w) (z : Coord) : w.next z ↔ w.strict := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    have hn := generic_edge hu ht hg e
    have eq := reconstruct hn (X x)
    rw [hw] at eq
    have b : 0 ≤ w.b := hb.elim le_of_lt (fun h => h.1.ge)
    have c : 0 ≤ w.c := hc.elim le_of_lt (fun h => h.1.ge)
    have a : 0 < w.a := by
      rcases ha with ha|⟨ha,_⟩
      · exact ha
      rw [ha,zero_smul,zero_add] at eq
      have hh := in_arc hu ht e b c zero_lt_one (by rw [one_smul]; exact eq.symm)
      exact (hh.elim hxu hxv).elim
    refine ⟨a,?_,?_⟩
    · rcases hb with hb|⟨hb,_⟩
      · exact hb
      rw [hb,zero_smul,add_zero] at eq
      exact (no_pole hg ⟨X u,generic_edge hu ht hg (contacts_rev e)⟩ a eq.symm).elim
    · rcases hc with hc|⟨hc,_⟩
      · exact hc
      rw [hc,zero_smul,add_zero] at eq
      exact (no_pole hg ⟨X v,hn⟩ a eq.symm).elim
  · rintro ⟨ha,hb,hc⟩
    exact ⟨Or.inl ha,Or.inl hb,Or.inl hc⟩

#print axioms arc_law
end N16.Graph.Sectors

