module
public import N16.Graph.Sectors.Dimension
public import N16.Graph.Counts

/-! # Directed edges and the rotation rule at a vertex -/

@[expose] public section

namespace N16.Graph.Sectors
open Finset
abbrev V := Fin 16
abbrev Dart (A : Adj) := {ij : V × V // A ij.1 ij.2 = true}
abbrev Edge (A : Adj) := {d : Dart A // d.val.1 < d.val.2}
abbrev Triangle (A : Adj) := {p : V × V × V //
  (A p.1 p.2.1 && A p.1 p.2.2 && A p.2.1 p.2.2) = true}

def src {A : Adj} (d : Dart A) := d.val.1
def dst {A : Adj} (d : Dart A) := d.val.2

structure Simple (A : Adj) : Prop where
  diag : ∀ i, A i i = false
  sym : ∀ i j, A i j = A j i

variable {A : Adj}

def rev (h : Simple A) (d : Dart A) : Dart A :=
  ⟨(dst d,src d),(h.sym _ _).trans d.property⟩

theorem rev_rev (h : Simple A) (d : Dart A) : rev h (rev h d) = d := rfl
theorem src_rev (h : Simple A) (d : Dart A) : src (rev h d) = dst d := rfl
theorem dst_rev (h : Simple A) (d : Dart A) : dst (rev h d) = src d := rfl

theorem dart_ne (h : Simple A) (d : Dart A) : src d ≠ dst d := by
  intro e
  have hd : A (src d) (dst d)=true := d.property
  rw [e,h.diag] at hd
  contradiction

theorem dart_ext {d e : Dart A} (h : src d = src e) (h' : dst d = dst e) : d = e :=
  Subtype.ext (Prod.ext h h')

def toDart (h : Simple A) (x : Edge A × Bool) : Dart A :=
  if x.2 then rev h x.1.val else x.1.val

theorem dart_bijective (h : Simple A) : Function.Bijective (toDart h) := by
  constructor
  · rintro ⟨⟨d,hd⟩,s⟩ ⟨⟨e,he⟩,t⟩ hdt
    change src d < dst d at hd
    change src e < dst e at he
    cases s <;> cases t
    · change d=e at hdt
      subst e
      rfl
    · change d=rev h e at hdt
      rw [hdt,src_rev,dst_rev] at hd
      exact (hd.not_ge he.le).elim
    · change rev h d=e at hdt
      rw [← hdt,src_rev,dst_rev] at he
      exact (he.not_ge hd.le).elim
    · change rev h d=rev h e at hdt
      have hh : d=e := congrArg (rev h) hdt
      subst e
      rfl
  · intro d
    rcases lt_or_gt_of_ne (dart_ne h d) with ht | ht
    · exact ⟨(⟨d,ht⟩,false),rfl⟩
    · exact ⟨(⟨rev h d,ht⟩,true),rfl⟩

theorem twice_edges (h : Simple A) : Fintype.card (Dart A) = Fintype.card (Edge A)*2 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (dart_bijective h)), Fintype.card_prod,
    Fintype.card_bool]

theorem dart_count (A : Adj) : Fintype.card (Dart A) = degreeSum A := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [degreeSum,deg,adjacent,Finset.card_filter]

theorem triangle_count (A : Adj) : Fintype.card (Triangle A) = orderedTriangles A := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,orderedTriangles]

/-- At every destination, follow the cyclic successor edge. The successor
never exchanges two neighbors or fixes one when degree is at least three. -/
structure Turns (A : Adj) where
  move : Dart A → Dart A
  along : ∀ d, src (move d) = dst d
  noTwo : ∀ d e, dst d = dst e → dst (move d) = src e → dst (move e) ≠ src d

variable (s : Simple A) (R : Turns A)

theorem Turns.ne_one (R : Turns A) (s : Simple A) (d : Dart A) : R.move d ≠ d := by
  intro e
  have := R.along d
  rw [e] at this
  exact dart_ne s d this

theorem Turns.noBack (R : Turns A) (d : Dart A) : dst (R.move d) ≠ src d :=
  fun h => R.noTwo d d rfl h h

theorem Turns.ne_two (R : Turns A) (d : Dart A) : R.move (R.move d) ≠ d := by
  intro e
  exact R.noBack d ((R.along (R.move d)).symm.trans (congrArg src e))

def Short (R : Turns A) (d : Dart A) : Prop := R.move (R.move (R.move d)) = d

instance (R : Turns A) : DecidablePred (Short R) := fun d =>
  inferInstanceAs (Decidable (R.move (R.move (R.move d)) = d))

/-- A dart on a three-cycle determines two ordered contact triangles, with
the vertex it turns at in the middle. -/
def orientation (s : Simple A) (R : Turns A)
    (x : {d // Short R d} × Bool) : Triangle A :=
  let d := x.1.val
  let e := R.move d
  let f := R.move e
  have h₁ : A (src d) (dst d) = true := d.property
  have h₂ : A (dst d) (dst e) = true := by
    rw [← R.along d]
    exact e.property
  have h₃ : A (dst e) (src d) = true := by
    have hc : R.move f = d := x.1.property
    rw [← R.along e,← hc,R.along f]
    exact f.property
  if x.2 then
    ⟨(dst e,dst d,src d),by
      simp only [Bool.and_eq_true]
      exact ⟨⟨(s.sym _ _).trans h₂,h₃⟩,(s.sym _ _).trans h₁⟩⟩
  else
    ⟨(src d,dst d,dst e),by
      simp only [Bool.and_eq_true]
      exact ⟨⟨h₁,(s.sym _ _).trans h₃⟩,h₂⟩⟩

theorem orientation_injective (s : Simple A) (R : Turns A) :
    Function.Injective (orientation s R) := by
  rintro ⟨⟨d,h⟩,b⟩ ⟨⟨e,g⟩,c⟩ eq
  have val := congrArg Subtype.val eq
  have hi := congrArg Prod.fst val
  have hj := congrArg (fun x => x.2.1) val
  have hk := congrArg (fun x => x.2.2) val
  have mid : dst d = dst e := by cases b <;> cases c <;> exact hj
  cases b <;> cases c
  · have de : d=e := dart_ext hi mid
    subst e
    rfl
  · exact (R.noTwo d e mid hk hi.symm).elim
  · exact (R.noTwo d e mid hi hk.symm).elim
  · have de : d=e := dart_ext hk mid
    subst e
    rfl

theorem triangles_short (s : Simple A) (R : Turns A) :
    Fintype.card {d // Short R d} * 2 ≤ orderedTriangles A := by
  have h := Fintype.card_le_of_injective (orientation s R) (orientation_injective s R)
  rw [Fintype.card_prod,Fintype.card_bool,triangle_count] at h
  exact h

def weight (R : Turns A) (d : Dart A) : ℕ := if Short R d then 4 else 3

theorem weight_lower (R : Turns A) (d : Dart A) : 3 ≤ weight R d := by
  unfold weight
  split <;> decide

theorem weight_total (R : Turns A) :
    ∑ d, weight R d = 3 * Fintype.card (Dart A) + Fintype.card {d // Short R d} := by
  have h (d : Dart A) : weight R d = 3 + if Short R d then 1 else 0 := by
    unfold weight
    split <;> rfl
  simp only [h,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.card_subtype,
    Finset.card_filter]
  rw [Nat.mul_comm]

theorem face_weight {F : Type} [DecidableEq F] (s : Simple A) (R : Turns A)
    (f : Dart A → F) (hr : ∀ d, f (R.move d) = f d) (d : Dart A) :
    12 ≤ ∑ e : Dart A with f e = f d, weight R e := by
  let b := R.move d
  let c := R.move b
  let t := R.move c
  have hd : d ≠ b := (R.ne_one s d).symm
  have hd' : d ≠ c := (R.ne_two d).symm
  have hb : b ≠ c := (R.ne_one s b).symm
  have h₁ : f b = f d := hr d
  have h₂ : f c = f d := (hr b).trans h₁
  have h₃ : f t = f d := (hr c).trans h₂
  by_cases h : Short R d
  · have sb : Short R b := congrArg R.move h
    have sc : Short R c := congrArg R.move sb
    have sub : ({d,b,c} : Finset (Dart A)) ⊆ univ.filter (fun e => f e = f d) := by
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [h₁,h₂]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := weight R) sub (fun _ _ _ => Nat.zero_le _))
    simp [hd,hd',hb,weight,h,sb,sc]
  · have ht : d ≠ t := fun e => h e.symm
    have ht' : b ≠ t := (R.ne_two b).symm
    have ht'' : c ≠ t := (R.ne_one s c).symm
    have sub : ({d,b,c,t} : Finset (Dart A)) ⊆ univ.filter (fun e => f e = f d) := by
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [h₁,h₂,h₃]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := weight R) sub (fun _ _ _ => Nat.zero_le _))
    simp only [sum_insert (show d ∉ ({b,c,t} : Finset (Dart A)) by simp [hd,hd',ht]),
      sum_insert (show b ∉ ({c,t} : Finset (Dart A)) by simp [hb,ht']),
      sum_insert (show c ∉ ({t} : Finset (Dart A)) by simp [ht'']),sum_singleton]
    have := weight_lower R d
    have := weight_lower R b
    have := weight_lower R c
    have := weight_lower R t
    omega

theorem face_bound {F : Type} [Fintype F] (s : Simple A) (R : Turns A)
    (f : Dart A → F) (onto : Function.Surjective f) (hr : ∀ d, f (R.move d) = f d) :
    24 * Fintype.card F ≤ 6 * degreeSum A + orderedTriangles A := by
  classical
  have h : (∑ _ : F, (12:ℕ)) ≤ ∑ i : F, ∑ e : Dart A with f e = i, weight R e := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨d,rfl⟩ := onto i
    exact face_weight s R f hr d
  rw [sum_fiberwise univ f (weight R),sum_const,card_univ,smul_eq_mul,weight_total,dart_count] at h
  have := triangles_short s R
  omega

end N16.Graph.Sectors
