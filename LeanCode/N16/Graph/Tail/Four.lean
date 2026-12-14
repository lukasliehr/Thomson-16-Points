module
public import N16.Graph.Tail.Sorted

/-! # Exact multiplicity of vertices of degree four -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset Sectors

def belowDegree (R d : ℕ) :=
  gather (Nat.xor (ones 16 14) (gate 14 (parallelBits 14 R) d)) 14

theorem below_at (R i : ℕ) {d : ℕ} (hd : d ≤ 32768) :
    (belowDegree R d).testBit i = decide (i < 14 ∧ bits (slot 16 R i) < d) := by
  unfold belowDegree
  rw [gather_bit]
  by_cases h : i < 14
  · change (decide (i < 14) && (slot 16 (ones 16 14 ^^^ gate 14 (parallelBits 14 R) d) i).testBit 0) = _
    rw [slot_xor,read_one h,gate_at (parallel_bits _ _) (by decide) hd h]
    split <;> simp_all
  · simp [h]

def fourBits (u v w a b : ℕ) :=
  Nat.lor (Nat.land u (Nat.land a b)) (Nat.lor (Nat.land v (Nat.xor a b))
    (Nat.xor w (Nat.land w (Nat.lor a b))))

def marks (R a b : ℕ) := fourBits (belowDegree R 3) (oldLow R) (belowDegree R 5) a b

def stamp (m R x y : ℕ) :=
  fourBits (scale m (belowDegree R 3)) (scale m (oldLow R)) (scale m (belowDegree R 5)) x y

theorem stamp_slot {m i : ℕ} (R x y : ℕ) (hi : i < m) :
    slot 16 (stamp m R x y) i = marks R (slot 16 x i) (slot 16 y i) := by
  have sm (d : ℕ) : belowDegree R d < 65536 := (gather_small _).trans (by decide)
  have so : oldLow R < 65536 := (gather_small _).trans (by decide)
  let u := scale m (belowDegree R 3)
  let v := scale m (oldLow R)
  let w := scale m (belowDegree R 5)
  change slot 16 ((u &&& (x &&& y)) ||| ((v &&& (x ^^^ y)) ||| (w ^^^ (w &&& (x ||| y))))) i = _
  simp only [slot_or,slot_and,slot_xor,u,v,w,read_scale (sm _) hi,read_scale so hi]
  rfl

variable {P : Patch} {a b R M T : ℕ} {e : Bool} {A : Adj}
variable {p : Equiv.Perm (Fin 16)} {stars bad : List Patch}

def markedCount (R a b : ℕ) (e : Bool) :=
  bits (marks R a b) + (if bits a + one e = 4 then 1 else 0) +
    (if bits b + one e = 4 then 1 else 0)

theorem marked_vertex (hp : P.n = 14) (hs : Stats P R M T)
    (s : Simple (full P a b e)) (h : ∀ i j, full P a b e i j = A (p i) (p j))
    (ok : Eligible A stars bad) {i : ℕ} (hi : i < 14) :
    one (tbit (marks R a b) i) = if deg A (p (Fin.ofNat 16 i)) = 4 then 1 else 0 := by
  rw [←deg_under h,old_degree hp hs s hi,tbit_eq_testBit]
  have hdeg := ok.degrees (p (Fin.ofNat 16 i))
  rw [←deg_under h,old_degree hp hs s hi] at hdeg
  change one (((belowDegree R 3 &&& (a &&& b)) |||
    ((oldLow R &&& (a ^^^ b)) ||| (belowDegree R 5 ^^^ (belowDegree R 5 &&& (a ||| b))))).testBit i) = _
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,below_at R i (by decide : 3 ≤ 32768),
    below_at R i (by decide : 5 ≤ 32768),oldLow_at,hi,true_and]
  generalize bits (slot 16 R i) = z at *
  simp only [tbit_eq_testBit] at hdeg ⊢
  cases ea : a.testBit i <;> cases eb : b.testBit i <;> simp [ea,eb,one] at hdeg ⊢ <;>
    split_ifs <;> omega

theorem marked_count (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad) (h : ∀ i j, full P a b e i j = A (p i) (p j)) :
    markedCount R a b e = degreeFour A := by
  have s : Simple (full P a b e) := ⟨fun i => (h i i).trans (ok.diag _),
    fun i j => (h i j).trans ((ok.comm _ _).trans (h j i).symm)⟩
  have d := hidden_degrees s
  rw [deg_under h,deg_under h] at d
  let f (i : ℕ) := if deg A (p (Fin.ofNat 16 i)) = 4 then 1 else 0
  have hg : degreeFour A = ∑ i ∈ range 16, f i := by
    rw [degreeFour,card_filter,← Fin.sum_univ_eq_sum_range]
    simp only [f,Fin.ofNat_val_eq_self]
    exact (Equiv.sum_comp p (fun i => if deg A i = 4 then (1:ℕ) else 0)).symm
  rw [hg,sum_range_succ,sum_range_succ _ 14]
  have low : bits (marks R a b) = ∑ i ∈ range 14, f i :=
    sum_congr rfl fun _ hi => marked_vertex hp hs s h ok (mem_range.mp hi)
  rw [markedCount,low,← d.1,← d.2]
  rfl

def markVector (R m x y : ℕ) (e : Bool) :=
  let u := Nat.sub 4 (one e)
  Nat.add (Nat.add (parallelBits m (stamp m R x y))
    (within m (parallelBits m x) u u)) (within m (parallelBits m y) u u)

theorem within_eq {m x b f i d} (h : Lanes m x b f) (small : b < 32768)
    (hd : d < 32768) (hi : i < m) :
    slot 16 (within m x d d) i = if f i = d then 1 else 0 := by
  change slot 16 (gate m x d &&& (ones 16 m ^^^ gate m x (d+1))) i = _
  rw [slot_and,slot_xor,read_one hi,gate_at h small (k := d) hd.le hi,
    gate_at h small (k := d+1) hd hi]
  split_ifs <;> first | rfl | omega

theorem new_mark (m x : ℕ) (e : Bool) :
    Lanes m (within m (parallelBits m x) (4-one e) (4-one e)) 1
      (fun i => if bits (slot 16 x i) + one e = 4 then 1 else 0) := by
  intro i hi
  rw [within_eq (parallel_bits _ _) (by decide) (by omega) hi]
  cases e <;> simp [one] <;> split_ifs <;> omega

theorem marked_lanes (R m x y : ℕ) (e : Bool) :
    Lanes m (markVector R m x y e) 16
      (fun i => markedCount R (slot 16 x i) (slot 16 y i) e) := by
  have l : Lanes m (parallelBits m (stamp m R x y)) 14
      (fun i => bits (marks R (slot 16 x i) (slot 16 y i))) := by
    intro i hi
    dsimp only
    rw [←stamp_slot R x y hi]
    exact parallel_bits _ _ i hi
  exact (l.add (new_mark m x e) (by decide)).add (new_mark m y e) (by decide)

#print axioms marked_count
end N16.Graph.Tail
