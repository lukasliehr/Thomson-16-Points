module
public import N16.Graph.Tail.Four

/-! # The two affine upper bounds on the degree-four count -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Separation.Net Finset Sectors

/-- h is either zero or one. Writing the two alternatives linearly
makes it possible to test the whole count table with a handful of masks. -/
theorem degree_four_limits {A : Adj} {m t : ℕ} (ok : Aggregate A)
    (ed : degreeSum A = 2*m) (tr : orderedTriangles A = 6*t) :
    ∃ h : ℕ, t+56 = 2*m+h ∧ h ≤ 1 ∧
      degreeFour A + m + 2*h ≤ 46 ∧ (degreeFour A + m + 2*h ≤ 45 ∨ 39 ≤ m+h) ∧
      (h=0 ∨ (37 ≤ m ∧ m ≤ 40)) := by
  have hhi := ok.2.1
  rcases ok.2.2 with z|z
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩

def leVec (m x k : ℕ) := Nat.xor (ones 16 m) (gate m x (Nat.succ k))

def capVec (m b t d s f : ℕ) :=
  let v := Nat.add (Nat.add f d) (Nat.mul 2 s)
  let a := Nat.add (Nat.mul 3 b) 58
  let c := Nat.mul 2 t
  let high := leVec m v (Nat.sub a c)
  let low := leVec m v (Nat.sub (Nat.pred a) c)
  let rich := gate m (Nat.add d s) (Nat.sub (Nat.add b 45) t)
  let isZero := leVec m s (Nat.sub (Nat.add (Nat.mul 2 b) 6) t)
  let mid := within m d (Nat.sub 37 b) (Nat.sub 40 b)
  Nat.land high (Nat.land (Nat.lor low rich) (Nat.lor isZero mid))

theorem leVec_at {m x b i k : ℕ} {F : ℕ → ℕ}
    (h : Lanes m x b F) (sm : b < 32768) (hk : k < 32768)
    (hi : i < m) (he : F i ≤ k) : slot 16 (leVec m x k) i = 1 := by
  change slot 16 (ones 16 m ^^^ gate m x (k+1)) i = _
  rw [slot_xor,read_one hi,gate_at h sm hk hi,if_neg (by omega)]
  rfl

theorem capVec_at {m b t d s f i h : ℕ} {D S F : ℕ → ℕ}
    (hd : Lanes m d 28 D) (hs : Lanes m s 468 S) (hf : Lanes m f 16 F)
    (hi : i < m) (hb : b ≤ 42)
    (he : S i + t = 2*b + 6 + h)
    (high : F i + (b+D i) + 2*h ≤ 46)
    (low : F i + (b+D i) + 2*h ≤ 45 ∨ 39 ≤ b+D i+h)
    (mid : h=0 ∨ 37 ≤ b+D i ∧ b+D i ≤ 40) :
    (slot 16 (capVec m b t d s f) i).testBit 0 = true := by
  let v := f + d + 2*s
  have hv : Lanes m v 980 (fun j => F j + D j + (S j + S j)) := by
    unfold v
    rw [two_mul]
    exact (hf.add hd (by decide)).add (hs.add hs (by decide)) (by decide)
  have he' := leVec_at (k := 3*b+58-2*t) hv (by decide) (by omega) hi (by omega)
  change (slot 16 (leVec m v (3*b+58-2*t) &&&
    ((leVec m v (3*b+57-2*t) ||| gate m (d+s) (b+45-t)) &&&
     (leVec m s (2*b+6-t) ||| within m d (37-b) (40-b)))) i).testBit 0 = _
  rw [slot_and,slot_and,slot_or,slot_or,he',Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_or,Nat.testBit_or,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  refine ⟨rfl,?_,?_⟩
  · rcases low with a|a
    · left
      rw [leVec_at hv (by decide) (by omega) hi (by omega)]
      rfl
    · right
      rw [gate_at (hd.add hs (by decide)) (by decide) (by omega) hi,if_pos (by omega)]
      rfl
  · rcases mid with a|a
    · left
      rw [leVec_at hs (by decide) (by omega) hi (by omega)]
      rfl
    · right
      rw [within_at hd (by decide) (by omega) hi (by omega) (by omega)]
      rfl

variable {P : Patch} {a b R M T : ℕ} {e : Bool} {A : Adj}
variable {p : Equiv.Perm (Fin 16)} {stars bad : List Patch}

def n4 (P : Patch) (R M T m x y : ℕ) (e : Bool) :=
  capVec m (Nat.add M (one e)) T (Nat.add (parallelBits m x) (parallelBits m y))
    (powerVector P m x y e) (markVector R m x y e)

set_option maxHeartbeats 600000 in
theorem n4_at {m j x y : ℕ} (hj : j < m) (hp : P.n = 14) (hs : Stats P R M T)
    (ok : Eligible A stars bad)
    (h : ∀ i l, full P (slot 16 x j) (slot 16 y j) e i l = A (p i) (p l)) :
    (slot 16 (n4 P R M T m x y e) j).testBit 0 = true := by
  let a := slot 16 x j
  let b := slot 16 y j
  have s : Simple (full P a b e) := ⟨fun i => (h i i).trans (ok.diag _),
    fun i j => (h i j).trans ((ok.comm _ _).trans (h j i).symm)⟩
  have ed : degreeSum A = 2 * (M + bits a + bits b + one e) := by
    rw [hs.2.1,←degree_under h,pairs_twice s,two_edges hp]
  have tr : orderedTriangles A = 6 * (T + added P a b e) := by
    rw [hs.2.2,←triangles_under h,triples_six s,two_triangles hp]
  obtain ⟨q,hq,hq',hu,hl,hm⟩ := degree_four_limits ok.counts ed tr
  have ff : markedCount R a b e = degreeFour A := marked_count hp hs ok h
  have hnum := numeric hp hs ok h
  obtain ⟨ha,hb,hc,_⟩ := hnum
  unfold a b at *
  apply capVec_at (b := M+one e) (h := q)
    ((parallel_bits m x).add (parallel_bits m y) (by decide))
    (power_lanes P _ x y e) (marked_lanes R _ x y e) hj
  all_goals try dsimp only [power]
  all_goals omega

#print axioms n4_at
end N16.Graph.Tail
