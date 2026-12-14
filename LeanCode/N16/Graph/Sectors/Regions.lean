module
public import N16.Graph.Sectors.Parity

/-! # The finite triangle-crossing law implies the Euler bound

For each even weighting, sum its intersections with an auxiliary ray to
the initial point of a dart, then add all outgoing weights before the
dart in the local angular order. This changes by the edge weight under
reversal and is unchanged when following the boundary of a region.
-/

@[expose] public section

namespace N16.Graph.Sectors
open Finset

variable {A : Adj} {α : Type} [LinearOrder α]

def lowerArc (k : Ranking A α) (v u w : V) : Bit :=
  if k.key v w < k.key v u then 1 else 0

def wedge (k : Ranking A α) (side : V → V → Bool) (v u w : V) : Bit :=
  if side v u then lowerArc k v u w else
    if k.key v u < k.key v w then 1 else 0

/-- The angular order at each point is cut at the direction towards the
auxiliary ray. A side flag distinguishes the two halves. -/
structure Regions (A : Adj) (α : Type) [LinearOrder α] where
  ranks : Ranking A α
  side : V → V → Bool
  opposite : ∀ u v, A u v = true → side u v ≠ side v u
  cross : V → Edge A → Bit
  inside : V → V → V → Bit
  law : ∀ u v, A u v = true → ∀ e : Edge A,
    cross u e + cross v e =
      (inside u v (start e) + inside u v (stop e)) +
      endpoint u (wedge ranks side u v) e + endpoint v (wedge ranks side v u) e

variable (s : Simple A) {z : Edge A → Bit}

theorem arc_step (s : Simple A) (hz : EvenFlow z) (k : Ranking A α)
    {v a b : V} (ha : a ∈ adjacent A v)
    (step : Immediate (adjacent A v) (k.key v) a b) :
    trace z v (lowerArc k v b) =
      trace z v (lowerArc k v a) + trace z v (single a) := by
  rw [← trace_add]
  rcases step.2 with he | ⟨hl,hr⟩
  · apply trace_congr s
    intro w hw
    have eq := Finset.ext_iff.mp he w
    simp only [before,mem_filter,hw,true_and,mem_insert] at eq
    by_cases h : w = a
    · subst w
      simp only [lowerArc,single,eq]
      simp
    · simp [lowerArc,single,h,eq]
  · have lo : trace z v (lowerArc k v b) = trace z v (fun _ => 1) := by
      rw [even_row hz]
      have h := trace_congr s z v (f := lowerArc k v b) (g := fun _ => 0) (by
        intro w hw
        apply if_neg
        intro h
        have hmem : w ∈ before (adjacent A v) (k.key v) b := mem_filter.mpr ⟨hw,h⟩
        rw [hl] at hmem
        exact notMem_empty _ hmem)
      rw [h]
      simp [trace,endpoint]
    rw [lo]
    apply trace_congr s
    intro w hw
    have hm : w ∈ insert a (before (adjacent A v) (k.key v) a) := hr.symm ▸ hw
    rcases mem_insert.mp hm with rfl | hm
    · simp [lowerArc,single]
    · have hlt := (mem_filter.mp hm).2
      have ne : w ≠ a := fun e => hlt.ne (congrArg (k.key v) e)
      simp [lowerArc,single,ne,hlt]

theorem wedge_trace (s : Simple A) (hz : EvenFlow z) (k : Ranking A α)
    (side : V → V → Bool) {v u : V} (hu : A v u = true) :
    trace z v (wedge k side v u) =
      trace z v (lowerArc k v u) + if side v u then 0 else trace z v (single u) := by
  cases h : side v u with
  | true =>
    have he : wedge k side v u = lowerArc k v u := by funext w; simp [wedge,h]
    rw [he,if_pos rfl,add_zero]
  | false =>
    rw [if_neg Bool.false_ne_true, ← trace_add]
    apply complement s hz
    intro w hw
    have hmem : u ∈ adjacent A v := mem_filter.mpr ⟨mem_univ _,hu⟩
    rcases lt_trichotomy (k.key v w) (k.key v u) with a | e | a
    · have ne : w ≠ u := fun e => a.ne (congrArg (k.key v) e)
      simp [wedge,h,lowerArc,single,a,a.not_gt,ne]
    · have e' : w = u := k.inj v hw hmem e
      subst w
      simp [wedge,h,lowerArc,single]
    · have ne : w ≠ u := fun e => a.ne' (congrArg (k.key v) e)
      simp [wedge,h,lowerArc,single,a,a.not_gt,ne]

def base (R : Regions A α) (z : Edge A → Bit) (v : V) : Bit :=
  ∑ e, R.cross v e * z e

theorem crossing_sum (R : Regions A α) (hz : EvenFlow z) {u v : V} (he : A u v = true) :
    base R z u + base R z v =
      trace z u (wedge R.ranks R.side u v) + trace z v (wedge R.ranks R.side v u) := by
  unfold base
  rw [← sum_add_distrib]
  calc
    _ = ∑ e, ((R.inside u v (start e) + R.inside u v (stop e)) +
      endpoint u (wedge R.ranks R.side u v) e +
      endpoint v (wedge R.ranks R.side v u) e) * z e := by
        refine sum_congr rfl fun e _ => ?_
        rw [← add_mul, R.law u v he]
    _ = _ := by
      have h := weighted_endpoints hz (R.inside u v)
      simp only [add_mul,sum_add_distrib] at h ⊢
      rw [h,zero_add]
      rfl

def sectorValue (R : Regions A α) (z : Edge A → Bit) (u v : V) : Bit :=
  base R z u + trace z u (lowerArc R.ranks u v)

theorem jump (s : Simple A) (R : Regions A α) (hz : EvenFlow z)
    {u v : V} (he : A u v = true) :
    sectorValue R z u v = sectorValue R z v u + trace z v (single u) := by
  have hn := (s.sym v u).trans he
  have hp := crossing_sum R hz he
  rw [wedge_trace s hz _ _ he,wedge_trace s hz _ _ hn, single_flip z v u] at hp
  have op := R.opposite u v he
  have hs : base R z u + base R z v =
      trace z u (lowerArc R.ranks u v) +
      (trace z v (lowerArc R.ranks v u) + trace z v (single u)) := by
    refine hp.trans ?_
    cases a : R.side u v <;> cases b : R.side v u <;>
      simp only [a,b,Bool.false_eq_true,if_false,if_true,add_zero] at op ⊢
    all_goals first | contradiction | ac_rfl
  unfold sectorValue
  rw [add_assoc]
  exact exchange _ _ _ _ hs

theorem regions_lower (s : Simple A) (R : Regions A α) (large : ∀ i, 3 ≤ deg A i) :
    6 * degreeSum A ≤ orderedTriangles A + 336 := by
  obtain ⟨turn, step⟩ := turn_exists s R.ranks large
  apply triangle_lower s turn
  intro z hz
  let p (d : Dart A) := sectorValue R z (src d) (dst d)
  refine ⟨p,?_,?_⟩
  · intro d
    unfold p
    have h := arc_step s hz R.ranks (incoming_mem s d) (step d)
    rw [turn.along,jump s R hz (show A (src d) (dst d) = true from d.property)]
    unfold sectorValue
    rw [h,add_assoc]
  · intro e
    change sectorValue R z (start e) (stop e) - sectorValue R z (stop e) (start e) = _
    rw [jump s R hz (show A (start e) (stop e) = true from e.val.property),
      add_sub_cancel_left, single_flip z (start e) (stop e),single_weight]

#print axioms regions_lower
end N16.Graph.Sectors
