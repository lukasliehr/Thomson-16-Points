module
public import N16.Graph.Sectors.Darts

/-!
# A finite-sector version of the Euler bound

For each even weighting of edges, find a Boolean value on directed edges
which stays constant under a turn. Across an edge its jump is the weight
of that edge. Quotienting by equality of all these values gives enough
classes for Euler's inequality. No classification of faces is needed.
-/

@[expose] public section

namespace N16.Graph.Sectors
open Finset

variable {A : Adj}

def start {A : Adj} (e : Edge A) : V := src e.val
def stop {A : Adj} (e : Edge A) : V := dst e.val

def Potential (h : Simple A) (R : Turns A) : Prop :=
  ∀ z : Edge A → Bit, boundary start stop z = 0 →
    ∃ p : Dart A → Bit, (∀ d, p (R.move d) = p d) ∧
      ∀ e : Edge A, p e.val - p (rev h e.val) = z e

/-- All functions which are constant along turns. -/
abbrev Invariants (R : Turns A) := {p : Dart A → Bit // ∀ d, p (R.move d) = p d}

def signature (R : Turns A) (d : Dart A) : Invariants R → Bit := fun p => p.val d

def face (R : Turns A) (d : Dart A) : Set.range (signature R) :=
  ⟨signature R d,d,rfl⟩

theorem face_move (R : Turns A) (d : Dart A) : face R (R.move d) = face R d :=
  Subtype.ext (funext fun p => p.property d)

theorem face_surj (R : Turns A) : Function.Surjective (face R) := by
  rintro ⟨x,d,rfl⟩
  exact ⟨d,rfl⟩

theorem triangle_lower (h : Simple A) (R : Turns A) (hp : Potential h R) :
    6 * degreeSum A ≤ orderedTriangles A + 336 := by
  classical
  by_cases hempty : IsEmpty (Dart A)
  · rw [← dart_count,Fintype.card_eq_zero_iff.mpr hempty]
    omega
  obtain ⟨d⟩ := not_isEmpty_iff.mp hempty
  let F := Set.range (signature R)
  let _ : Fintype F := Fintype.ofFinite F
  have lower := incidence_lower (E := Edge A) start stop
    (fun e => face R e.val) (fun e => face R (rev h e.val)) (0:V) (face R d)
    (fun z hz => by
      obtain ⟨p,hp',he⟩ := hp z hz
      exact ⟨fun f => f.val ⟨p,hp'⟩,he⟩)
  have upper := face_bound h R (face R) (face_surj R) (face_move R)
  have twice : degreeSum A = Fintype.card (Edge A)*2 := (dart_count A).symm.trans (twice_edges h)
  rw [Fintype.card_fin] at lower
  omega

#print axioms triangle_lower
end N16.Graph.Sectors
