module
public import N16.Typed.Bridge
public import N16.Zonal.Restrictions

/-!
# The tighter whole cell used by the twelfth alternative

Here the domain uses the gap and the common-neighbour estimate. The key
has at most two common contacts at each nonedge.
-/
@[expose] public section
namespace N16.Typed
open N11.Circ N16.Zonal N16.Cover CAP.Wsos

def tightIval : Nat → Ival
| 0 => ⟨3,0,10,717,0,1000⟩
| 1 => ⟨1,0,2,717,0,1000⟩
| 2 => ⟨0,1,1,0,3,20⟩
| 3 => ⟨0,41,50,3,0,10⟩
| _ => ⟨0,1357,1717,3,0,10⟩

noncomputable def tightOk (W k B : Nat) (dm : Dom) : Bool :=
  slab W k B && graphFits k B &&
  every (fun j => every (fun i => Nat.blt (tag B i j) 5 &&
    ivalBeq (dm.iv i j) (tightIval (tag B i j))) j) 16

private theorem tight_eq (r : ℕ) (h : r < 5) :
    (tightIval r).lo = lowDot r ∧ (tightIval r).hi = highDot r := by
  interval_cases r <;> norm_num [tightIval, Ival.lo, Ival.hi,lowDot,highDot,lowerDot]

theorem tight_sound {W k B : ℕ} {dm : Dom} (h : tightOk W k B dm = true)
    {x : Family} (hx : Minimum x) (hin : InBox W x) : InCell 16 dm.iv x order := by
  unfold tightOk at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have hm := marked_of_slab h.1.1 hin
  intro i j ij hj
  have hi := ij.trans hj
  have t := (every_iff _ _).mp ((every_iff _ _).mp h.2 _ hj) _ ij
  rw [Bool.and_eq_true,Nat.blt_eq] at t
  have g := (every_iff _ _).mp ((every_iff _ _).mp h.1.2 _ hj) _ ij
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at g
  have lt : order i < order j := Fin.lt_def.mpr (by rw [order_val hi,order_val hj]; exact ij)
  have he : tag B i j = expected k (order i) (order j) := by
    rw [order_val hi,order_val hj]
    exact g.2
  obtain ⟨a,b⟩ := tight_eq _ t.1
  rw [ivalBeq_eq t.2,a,b]
  exact marked_bounds hx hx.gap hm _ _ lt.ne _ g.1 he

end N16.Typed
