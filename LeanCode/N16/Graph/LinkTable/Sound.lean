module
public import Certificates.LinkTable.Checks

/-!
# Using a link table at an arbitrary vertex

The list B may be in any order. For an attachment the new vertex is
required to be a true neighbour outside B. The table therefore applies
also when several of the visible vertices have been closed.
-/
@[expose] public section
namespace N16.Graph.LinkTable
open N11.Circ Finset N16.Cover
set_option maxHeartbeats 1500000

variable {X : Family} {v : Fin 16} {B : ℕ → Fin 16} {d G Z r : ℕ}
    {P : Patch} {p : ℕ → Fin 16} {T : Table}

private theorem image_size (h : Partial X v d G Z B) :
    ((range d).image B).card = d := by
  have hh : Set.InjOn B (range d) :=
    fun i hi j hj e => h.inj i j (mem_range.mp hi) (mem_range.mp hj) e
  rw [card_image_of_injOn hh,card_range]

private theorem image_sub (h : Partial X v d G Z B) :
    (range d).image B ⊆ neighbors X v := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.mem j (mem_range.mp hj)

theorem Partial.le (h : Partial X v d G Z B) : d ≤ degree X v := by
  simpa only [degree,image_size h] using card_le_card (image_sub h)

theorem Partial.lt (h : Partial X v d G Z B) {y : Fin 16}
    (hy : y ∈ neighbors X v) (hn : ∀ i < d, B i ≠ y) : d < degree X v := by
  have e : (range d).image B ⊂ neighbors X v := by
    refine ⟨image_sub h,?_⟩
    intro ht
    obtain ⟨i,hi,he⟩ := mem_image.mp (ht hy)
    exact hn i (mem_range.mp hi) he
  simpa only [image_size h,degree] using card_lt_card e

theorem d5_six (h : Partial X v 5 G Z B) (h6 : degree X v ≤ 6)
    {y : Fin 16} (hy : y ∈ neighbors X v) (hn : ∀ i < 5, B i ≠ y) :
    degree X v = 6 := by have := h.lt hy hn;omega

private theorem leaf_mem (hs : starOk P = true) (h : Fits X p P)
    {i : ℕ} (hi : i < P.n.pred) : p (i+1) ∈ neighbors X (p 0) := by
  simp only [starOk,Bool.and_eq_true,Nat.blt_eq] at hs
  have hi' : i+1 < P.n := by have := Nat.pred_eq_sub_one (n := P.n); omega
  have ne : p 0 ≠ p (i+1) := fun e => (Nat.succ_ne_zero i) (h.inj _ _ hs.1.1 hi' e).symm
  exact mem_filter.mpr ⟨mem_univ _,ne,(h.adj 0 (i+1) hs.1.1 hi' (Nat.succ_ne_zero _).symm).mp
    ((every_iff _ _).mp hs.2 i hi)⟩

private theorem leaf_of_mem (hs : starOk P = true) (h : Fits X p P)
    {y : Fin 16} (hy : y ∈ neighbors X (p 0)) :
    ∃ k < P.n.pred, p (k+1) = y := by
  simp only [starOk,Bool.and_eq_true,Nat.blt_eq] at hs
  obtain ⟨_,hne,hadj⟩ := mem_filter.mp hy
  obtain ⟨i,hi,he⟩ := h.closed 0 hs.1.1 hs.1.2 y hadj
  cases i with
  | zero => exact (hne he).elim
  | succ k => exact ⟨k,by have := Nat.pred_eq_sub_one (n := P.n); omega,he⟩

private theorem leaf_edge (h : Fits X p P) {i j : ℕ} (hi : i < P.n.pred)
    (hj : j < P.n.pred) (ne : i ≠ j) :
    leafEdge P.edges i j = contacts X (p (i+1)) (p (j+1)) := by
  have a : i+1 < P.n := by have := Nat.pred_eq_sub_one (n := P.n); omega
  have b : j+1 < P.n := by have := Nat.pred_eq_sub_one (n := P.n); omega
  have q : p (i+1) ≠ p (j+1) := fun e => ne (Nat.succ.inj (h.inj _ _ a b e))
  unfold leafEdge
  apply Bool.eq_iff_iff.mpr
  rw [contacts_iff,and_iff_right q]
  exact h.adj _ _ a b (by have := Nat.pred_eq_sub_one (n := P.n); omega)

theorem Accepted.result (ht : Accepted T r P) (h : Fits X p P)
    (hp : Partial X (p 0) d G Z B) :
    Result X (p 0) d B (lookup T d G Z) ∧
    (degree X (p 0) = d → tied (lookup T d G Z) = same P (root r)) := by
  have hdeg : degree X (p 0) = P.n.pred := by
    have := star_degree ht.star h
    rw [Nat.pred_eq_sub_one];omega
  have hc : cost X (p 0) = linkCost P := by
    unfold cost linkCost
    rw [hdeg,incident_link ht.star h]
  have se : ∀ i : ℕ, ∃ w, i < d → w < P.n.pred ∧ p (w+1) = B i := by
    intro i
    by_cases hi : i < d
    · obtain ⟨w,hw,he⟩ := leaf_of_mem ht.star h (hp.mem i hi)
      exact ⟨w,fun _ => ⟨hw,he⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose q hq using se
  have qinj (i j : ℕ) (ij : i < j) (hj : j < d) : q i ≠ q j := by
    intro eq
    apply ij.ne
    refine hp.inj _ _ (ij.trans hj) hj ?_
    rw [←(hq i (ij.trans hj)).2,←(hq j hj).2,eq]
  obtain ⟨f,fe,hf⟩ := find_prefix ht.check (hp.le.trans_eq hdeg)
    (fun i hi => (hq i hi).1) qinj
  have fi (i : ℕ) (hi : i < d) : f i < P.n.pred ∧ p (f i+1) = B i := by
    rw [fe i hi];exact hq i hi
  have hG : induced P.edges f d = G := by
    refine induced_eq hp.graph_lt fun i j ij hj => ?_
    have hi := ij.trans hj
    have ne : f i ≠ f j := by rw [fe i hi,fe j hj];exact qinj i j ij hj
    rw [leaf_edge h (fi i hi).1 (fi j hj).1 ne,(fi i hi).2,(fi j hj).2,hp.adj i j ij hj]
  have hC : ∀ i < d, tbit Z i = true → ∀ w < P.n.pred, unused f d w = true →
      leafEdge P.edges (f i) w = false := by
    intro i hi he w hw hu
    have un := unused_iff.mp hu
    rw [leaf_edge h (fi i hi).1 hw (un i hi),(fi i hi).2]
    apply Bool.eq_false_iff.mpr
    intro edge
    obtain ⟨j,hj,be⟩ := hp.closed i hi he _ (leaf_mem ht.star h hw) edge
    have jf := (fi j hj).1
    exact un j hj (Nat.succ.inj (h.inj _ _ (show f j+1 < P.n by have := Nat.pred_eq_sub_one (n := P.n); omega)
      (show w+1 < P.n by have := Nat.pred_eq_sub_one (n := P.n); omega) ((fi j hj).2.trans be)))
  obtain ⟨hd,hl,hh,he,ha⟩ := row_spec (inspect_row hf hG hp.closed_lt hC)
  refine ⟨⟨by rwa [hdeg],by rwa [hc],by rwa [hc],?_⟩,fun h => he (h.symm.trans hdeg)⟩
  intro y hy miss m hm hm'
  obtain ⟨w,hw,rfl⟩ := leaf_of_mem ht.star h hy
  have un (i : ℕ) (hi : i < d) : f i ≠ w := by
    intro e
    apply miss i hi
    rw [←(fi i hi).2,e]
  have eq : attachment P.edges f d w = m := by
    refine attachment_eq hm fun i hi => ?_
    rw [leaf_edge h (fi i hi).1 hw (un i hi),(fi i hi).2,hm' i hi]
  rw [←eq]
  exact ha w hw (unused_iff.mpr un)

theorem sound (hr : r ≤ 5) (h : Reaches X v links) (ha : Avoids X (earlier r))
    (hp : Partial X v d G Z B) : Result X v d B (lookup (table r) d G Z) := by
  obtain ⟨P,hP,p,rfl,hp'⟩ := h
  rcases covers hr P hP with he|ht
  · exact (ha P he ⟨p,hp'⟩).elim
  · exact (ht.result hp' hp).1

theorem tied_iff (hr : r ≤ 5) (h : Reaches X v links) (ha : Avoids X (earlier r))
    (hp : Partial X v d G Z B) (hd : degree X v = d) :
    tied (lookup (table r) d G Z) = true ↔ ∃ p, p 0 = v ∧ Fits X p (root r) := by
  constructor
  · intro tie
    obtain ⟨P,hP,p,rfl,hp'⟩ := h
    rcases covers hr P hP with he|ht
    · exact (ha P he ⟨p,hp'⟩).elim
    have eq := (ht.result hp' hp).2 hd
    rw [eq,same_iff] at tie
    subst P
    exact ⟨p,rfl,hp'⟩
  · rintro ⟨p,rfl,hp'⟩
    rcases covers hr (root r) (root_mem hr) with he|ht
    · exact (ha _ he ⟨p,hp'⟩).elim
    rw [(ht.result hp' hp).2 hd,same_iff]

/-- info: 'N16.Graph.LinkTable.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound
/-- info: 'N16.Graph.LinkTable.tied_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tied_iff

end N16.Graph.LinkTable
