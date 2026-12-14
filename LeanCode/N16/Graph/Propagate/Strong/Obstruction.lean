module
public import N16.Graph.Propagate.Strong.Sphere
public import N16.Graph.Propagate.Strong.Typed
public import N16.Crossing.NoFour
public import N16.Triples.Conclude

/-!
# Three common neighbours cannot span exactly one edge

Choose the endpoint closer to the isolated common neighbour. Degree at
least four gives a further contact there. The tangent-circle inequality
forces this contact to meet the isolated neighbour and at least one of
the original pair. Both options violate a verified energy estimate.
-/
@[expose] public section
namespace N16.Graph.Fan.Strong
open N11.Circ N16.Crossing Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000

abbrev I := Fin 16
def Common (x : Family) (i j k : I) := contacts x i k = true ∧ contacts x j k = true

variable {x : Family} {i j u v w z : I}

theorem symm (e : contacts x i j = true) : contacts x j i = true := by
  rw [(Sectors.simple_contacts x).sym];exact e

theorem rev (e : contacts x i j = false) : contacts x j i = false := by
  rw [(Sectors.simple_contacts x).sym];exact e

private theorem close (hx : Minimum x) (h : contacts x i j = true) :
    Related (x i) (x j) :=
  ⟨(contacts_iff.mp h).2,(hx.cap _ _ (contacts_iff.mp h).1).le⟩

private theorem far (ne : i ≠ j) (h : contacts x i j = false) :
    ⟪x i,x j⟫ ≤ 3/10 :=
  le_of_not_ge (fun e => Bool.false_ne_true (h.symm.trans (contacts_iff.mpr ⟨ne,e⟩)))

private theorem chain (hx : Minimum x)
    (ij : i ≠ j) (uw : u ≠ w) (vw : v ≠ w) (iz : i ≠ z) (vz : v ≠ z)
    (hij : contacts x i j = false)
    (hu : Common x i j u) (hv : Common x i j v) (hw : Common x i j w)
    (uv : contacts x u v = true) (nu : contacts x u w = false)
    (nv : contacts x v w = false) (hz : contacts x i z = false)
    (jz : contacts x j z = true) (uz : contacts x u z = true)
    (nz : contacts x v z = false) (wz : contacts x w z = true) : False := by
  let p : ℕ → I
    | 0 => i
    | 1 => j
    | 2 => u
    | 3 => v
    | 4 => w
    | _ => z
  have pair (a b : ℕ) (ab : a < b) (hb : b < 6) :
      p a ≠ p b ∧ adjG 22782 a b = contacts x (p a) (p b) := by
    have ha := ab.trans hb
    have yes {l k : I} (h : contacts x l k = true) :
        l ≠ k ∧ true = contacts x l k := ⟨(contacts_iff.mp h).1,h.symm⟩
    have no {l k : I} (n : l ≠ k) (h : contacts x l k = false) :
        l ≠ k ∧ false = contacts x l k := ⟨n,h.symm⟩
    interval_cases a <;> interval_cases b <;> first
      | omega
      | exact no ij hij
      | exact yes hu.1
      | exact yes hu.2
      | exact yes hv.1
      | exact yes hv.2
      | exact yes hw.1
      | exact yes hw.2
      | exact yes uv
      | exact no uw nu
      | exact no vw nv
      | exact no iz hz
      | exact yes jz
      | exact yes uz
      | exact no vz nz
      | exact yes wz
  apply Chain.excluded hx
  refine ⟨p,?_,?_,?_⟩
  · intro l k hl hk e
    rcases lt_trichotomy l k with h|h|h
    · exact ((pair l k h hk).1 e).elim
    · exact h
    · exact ((pair k l h hl).1 e.symm).elim
  · intro l k hl hk ne
    change adjG 22782 l k = true ↔ _
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [(pair l k lt hk).2,contacts_iff]
      exact and_iff_right (pair l k lt hk).1
    · rw [adjG_symm _ ne,(pair k l lt hl).2,(Sectors.simple_contacts x).sym,contacts_iff]
      exact and_iff_right (pair k l lt hl).1.symm
  · intro l hl h
    change tbit 0 l = true at h
    rw [tbit_eq_testBit,Nat.zero_testBit] at h
    contradiction

private theorem four (hx : Minimum x)
    (ij : i ≠ j) (hij : contacts x i j = false)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z)
    (hu : Common x i j u) (hv : Common x i j v)
    (hw : Common x i j w) (hz : Common x i j z) : False := by
  let T : Finset I := {u,v,w,z}
  have e : T.card = 4 := by simp [T,uv,uw,uz,vw,vz,wz]
  have sub : T ⊆ adjacent (contacts x) i ∩ adjacent (contacts x) j := by
    intro k hk
    simp only [mem_inter,adjacent,mem_filter,mem_univ,true_and]
    simp only [T,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> assumption
  have h := (card_le_card sub).trans (FourCommon.maximum hx ij hij)
  omega

private theorem choose_fourth (hx : Minimum x)
    (ij : i ≠ j) (hu : Common x i j u) (hv : Common x i j v)
    (uv : contacts x u v = true) :
    ∃ z, i ≠ z ∧ j ≠ z ∧ v ≠ z ∧ contacts x u z = true ∧ contacts x v z = false := by
  have nr : ¬ neighbors x u ⊆ ({i,j,v} : Finset I) := by
    intro e
    have := (hx.degrees u).1.trans (card_le_card e)
    have h₀ : ({i,j,v} : Finset I).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (by
        exact (card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp nr
  simp only [mem_insert,mem_singleton,not_or] at hz'
  have uz : contacts x u z = true := contacts_iff.mpr (mem_filter.mp hz).2
  refine ⟨z,Ne.symm hz'.1,Ne.symm hz'.2.1,Ne.symm hz'.2.2,uz,?_⟩
  apply Bool.eq_false_iff.mpr
  intro vz
  have sub : ({i,j,z} : Finset I) ⊆ adjacent (contacts x) u ∩ adjacent (contacts x) v := by
    intro k hk
    simp only [mem_inter,adjacent,mem_filter,mem_univ,true_and]
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact ⟨symm hu.1,symm hv.1⟩
    · exact ⟨symm hu.2,symm hv.2⟩
    · exact ⟨uz,vz⟩
  have h := (card_le_card sub).trans (Sectors.common_limit hx.1.1
    (fun i j ne => (hx.cap i j ne).le) hx.noFour uv)
  simp [ij,Ne.symm hz'.1,Ne.symm hz'.2.1] at h

private theorem oriented (hx : Minimum x)
    (ij : i ≠ j) (hij : contacts x i j = false)
    (uw : u ≠ w) (vw : v ≠ w)
    (hu : Common x i j u) (hv : Common x i j v) (hw : Common x i j w)
    (uv : contacts x u v = true) (nu : contacts x u w = false) (nv : contacts x v w = false)
    (ord : ⟪x v,x w⟫ ≤ ⟪x u,x w⟫) : False := by
  obtain ⟨z,iz,jz,vz,uz,nz⟩ := choose_fourth hx ij hu hv uv
  have wz : w ≠ z := by intro e;rw [e,uz] at nu;contradiction
  obtain ⟨zw,alt⟩ := sphere (hx.1.1 u) (hx.1.1 v) (hx.1.1 i) (hx.1.1 j) (hx.1.1 w) (hx.1.1 z)
    (close hx uv) (close hx (symm hu.1)) (close hx (symm hu.2)) (close hx uz)
    (far uw nu) ord (close hx (symm hv.1)) (close hx (symm hv.2))
    (far ij hij) (contacts_iff.mp hw.1).2 (contacts_iff.mp hw.2).2
    (far vz nz) (hx.cap i z iz).le (hx.cap j z jz).le
  have e := symm (contacts_iff.mpr ⟨wz.symm,zw⟩)
  cases it : contacts x i z
  · have jt : contacts x j z = true := by
      exact contacts_iff.mpr ⟨jz,alt.resolve_left fun h => Bool.false_ne_true
        (it.symm.trans (contacts_iff.mpr ⟨iz,h⟩))⟩
    exact chain hx ij uw vw iz vz hij hu hv hw uv nu nv it jt uz nz e
  · cases jt : contacts x j z
    · exact chain hx ij.symm uw vw jz vz (rev hij) ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩
        ⟨hw.2,hw.1⟩ uv nu nv jt it uz nz e
    · exact four hx ij hij (contacts_iff.mp uv).1 uw (contacts_iff.mp uz).1 vw vz wz
        hu hv hw ⟨it,jt⟩

theorem no_single (hx : Minimum x)
    (ij : i ≠ j) (hij : contacts x i j = false)
    (uw : u ≠ w) (vw : v ≠ w)
    (hu : Common x i j u) (hv : Common x i j v) (hw : Common x i j w)
    (uv : contacts x u v = true) (nu : contacts x u w = false)
    (nv : contacts x v w = false) : False := by
  rcases le_total ⟪x v,x w⟫ ⟪x u,x w⟫ with h|h
  · exact oriented hx ij hij uw vw hu hv hw uv nu nv h
  · exact oriented hx ij hij vw uw hv hu hw (symm uv) nv nu h

end N16.Graph.Fan.Strong
