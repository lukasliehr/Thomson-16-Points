module
public import N16.Triples.Statistics
public import N16.Graph.Sectors.Bounds

/-!
# Summing the degree and common-neighbor multipliers

Each weighted contribution on a fixed pair is nonnegative after summing
over the fourteen possible third labels. At a nonedge the coefficient
of the common-neighbor constraint must be identically zero.
-/
@[expose] public section
namespace N16.Triples.Statistics
open Finset Graph
open N16.Separation (others others_iff card_others)
set_option maxHeartbeats 1500000
noncomputable section

def page (A : Adj) (i j k : I) := (A i j).toNat + (A i k).toNat + (A j k).toNat

theorem flag_cast (A : Adj) (i j : I) : ((A i j).toNat:ℝ) = flag A i j := by
  unfold flag
  cases A i j <;> simp

theorem flag_symm {x : Family} (i j : I) : flag (contacts x) j i = flag (contacts x) i j := by
  unfold flag
  rw [(Sectors.simple_contacts x).sym]

theorem flag_others (A : Adj) (hd : ∀ i, A i i = false) {i j : I} (ne : i ≠ j) :
    ∑ k ∈ others i j, flag A i k = (deg A i : ℝ) - flag A i j := by
  rw [← flag_degree,← add_sum_erase _ _ (mem_univ i),
    ←add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
  have he : flag A i i = 0 := by simp [flag,hd]
  rw [he,zero_add,others]
  ring

theorem pages_others (A : Adj) (hd : ∀ i, A i i = false) (i j : I) :
    ∑ k ∈ others i j, (if (A i k).toNat + (A j k).toNat = 2 then (1:ℝ) else 0)
      = ((adjacent A i ∩ adjacent A j).card:ℝ) := by
  rw [←sum_filter]
  have he : (others i j).filter (fun k => (A i k).toNat+(A j k).toNat=2) =
      adjacent A i ∩ adjacent A j := by
    ext k
    rw [mem_filter,others_iff,mem_inter]
    simp only [adjacent,mem_filter,mem_univ,true_and]
    by_cases h : k=i
    · subst k
      simp [hd]
    by_cases h' : k=j
    · subst k
      simp [hd]
    cases A i k <;> cases A j k <;> simp [h,h']
  rw [he]
  simp

private theorem average {d e f t l u c : ℝ} (hd : 4 ≤ d ∧ d ≤ 6) (he : 4 ≤ e ∧ e ≤ 6)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hc : 0 ≤ c) (hf : c = 0 ∨ f ≤ 2) :
    0 ≤ (d+e-2*t - (8-2*t))*l + ((12-2*t)-(d+e-2*t))*u + (2-f)*c := by
  refine add_nonneg (add_nonneg (mul_nonneg (by linarith) hl) (mul_nonneg (by linarith) hu)) ?_
  rcases hf with h|h
  · rw [h,mul_zero]
  · exact mul_nonneg (by linarith) hc

theorem pay_sum (s : Statistics) (hz : s.shared 0 = [])
    {x : Family} (hx : Minimum x) (hb : Degrees (contacts x))
    (hq : ¬ Realizes x clique4) (i j : I) (ij : i ≠ j) (u t : ℝ) :
    ∑ k ∈ others i j, s.payment (page (contacts x) i j k) (contacts x i j).toNat u t
      ≤ 14 * s.fixed (contacts x i j).toNat u t := by
  let A := contacts x
  let e := (A i j).toNat
  have hd := (Sectors.simple_contacts x).diag
  have hi : (∑ k ∈ others i j, flag A i k) = (deg A i:ℝ) - flag A i j := flag_others A hd ij
  have hj : (∑ k ∈ others i j, flag A j k) = (deg A j:ℝ) - flag A i j := by
    rw [show others i j = others j i by ext k;rw [others_iff,others_iff,and_comm],
      flag_others A hd ij.symm]
    unfold A
    rw [flag_symm i j]
  have htotal : ∑ k ∈ others i j, ((page A i j k-e:ℕ):ℝ) =
      (deg A i:ℝ) + deg A j - 2*e := by
    have row (k : I) : ((page A i j k-e:ℕ):ℝ) = flag A i k + flag A j k := by
      unfold page e
      rw [add_assoc,Nat.add_sub_cancel_left,Nat.cast_add,flag_cast,flag_cast]
    simp only [row,sum_add_distrib,hi,hj]
    unfold e
    rw [flag_cast]
    ring
  have hcom : (∑ k ∈ others i j, if page A i j k-e=2 then (1:ℝ) else 0) =
      ((adjacent A i ∩ adjacent A j).card:ℝ) := by
    simp only [e,page,add_assoc,Nat.add_sub_cancel_left]
    exact pages_others A hd i j
  have hn : squares (s.shared e) u = 0 ∨ ((adjacent A i ∩ adjacent A j).card:ℝ) ≤ 2 := by
    cases h : A i j
    · left
      simp [e,h,hz,squares]
    · right
      exact_mod_cast Sectors.common_limit hx.1.1 (fun i j ne => (hx.cap i j ne).le) hq h
  have range' (a : I) : 4 ≤ (deg A a:ℝ) ∧ (deg A a:ℝ) ≤ 6 := by exact_mod_cast hb a
  have havg := average (t := (e:ℝ)) (range' i) (range' j) (squares_nonneg (s.lower e) u)
    (squares_nonneg (s.upper e) u) (squares_nonneg _ _) hn
  have he : e ≤ 1 := by unfold e;cases A i j <;> decide
  change (∑ k ∈ others i j, s.payment (page A i j k) e u t) ≤ 14 * s.fixed e u t
  simp only [payment,sum_sub_distrib,←sum_mul,sum_const,card_others ij,nsmul_eq_mul,htotal,hcom]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : e ≤ 4),Nat.cast_sub (by omega : e ≤ 6)]
  push_cast
  linarith

end
end N16.Triples.Statistics
