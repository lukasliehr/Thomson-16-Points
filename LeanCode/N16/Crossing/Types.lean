module
public import N16.Crossing.Geometry
public import N16.Triples.Stationary

/-!
# Five triple types for a quadrilateral with marked diagonal pairs

Indices 0,1 and 2,3 form the two diagonal pairs. The four remaining
pairs among those indices are the sides. The other twelve indices
constitute the second class.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Crossing
open N16.Triples CAP.ThreePoint Finset

inductive Edge
  | side | diagonal | mixed | outside
  deriving DecidableEq

inductive Kind
  | ssd | sxx | dxx | xxy | yyy
  deriving DecidableEq

instance : Fintype Edge := ⟨{.side,.diagonal,.mixed,.outside},by intro e;cases e <;> simp⟩
instance : Fintype Kind := ⟨{.ssd,.sxx,.dxx,.xxy,.yyy},by intro c;cases c <;> simp⟩

def marked (i : I) := decide (i.val < 4)
def color (i : I) : ℕ := cond (marked i) 0 1

def edge (i j : I) : Edge :=
  match marked i, marked j with
  | true, true => if i.val / 2 = j.val / 2 then .diagonal else .side
  | false, false => .outside
  | _, _ => .mixed

def kind (i j k : I) : Kind :=
  match marked i, marked j, marked k with
  | true,true,true => .ssd
  | true,true,false => if edge i j = .side then .sxx else .dxx
  | true,false,true => if edge i k = .side then .sxx else .dxx
  | false,true,true => if edge j k = .side then .sxx else .dxx
  | false,false,false => .yyy
  | _,_,_ => .xxy

abbrev Shape := Bool × Bool × Bool × Edge × Edge × Edge

def template : Kind → Shape
  | .ssd => (true,true,true,.side,.side,.diagonal)
  | .sxx => (true,true,false,.side,.mixed,.mixed)
  | .dxx => (true,true,false,.diagonal,.mixed,.mixed)
  | .xxy => (true,false,false,.mixed,.mixed,.outside)
  | .yyy => (false,false,false,.outside,.outside,.outside)

def shape (i j k : I) : Shape :=
  (marked i, marked j, marked k, edge i j, edge i k, edge j k)

abbrev Ordered (i j k : I) := shape i j k = template (kind i j k)

theorem color_lt : ∀ i, color i < 2 := by decide +kernel

theorem color_card (a : ℕ) (ha : a < 2) :
    (univ.filter fun i => color i = a).card = if a = 0 then 4 else 12 := by
  interval_cases a <;> decide +kernel

theorem edge_symm : ∀ i j, edge j i = edge i j := by decide +kernel

theorem kind_symm : ∀ i j k, kind j i k = kind i j k := by decide +kernel

theorem kind_cycle : ∀ i j k, kind j k i = kind i j k := by decide +kernel

set_option synthInstance.maxSize 4096 in
theorem exists_order : ∀ i j k : I, Distinct3 i j k →
    Ordered i j k ∨ Ordered j k i ∨ Ordered k i j := by
  unfold Ordered Distinct3
  decide +kernel

def multiplicity : Edge → Kind → ℕ
  | .side, .ssd => 2
  | .side, .sxx => 12
  | .diagonal, .ssd => 2
  | .diagonal, .dxx => 12
  | .mixed, .sxx => 2
  | .mixed, .dxx => 1
  | .mixed, .xxy => 11
  | .outside, .xxy => 4
  | .outside, .yyy => 10
  | _,_ => 0

def frequency : Edge → ℕ
  | .side => 8
  | .diagonal => 4
  | .mixed => 96
  | .outside => 132

theorem third_counts (c : Kind) : ∀ i j : I, i ≠ j →
    ((univ.filter fun k => i ≠ k ∧ j ≠ k).filter (fun k => kind i j k = c)).card
      = multiplicity (edge i j) c := by cases c <;> decide +kernel

theorem edge_counts (e : Edge) :
    ((univ.filter fun p : I × I => p.1 ≠ p.2).filter (fun p => edge p.1 p.2 = e)).card
      = frequency e := by cases e <;> decide +kernel

end N16.Crossing
