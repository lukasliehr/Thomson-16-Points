module
public import N16.Graph.Fan.Filter
public import N16.Graph.Propagate.Query
public import N16.Triples.Conclude
/-! # The initial link of a point about to be inserted -/
@[expose] public section
namespace N16.Graph.Fan
open CAP N11.Circ Finset N16.Cover
set_option maxHeartbeats 1500000

def Blank (n R : ℕ) :=
  ∀ i j : ℕ, i < 15 → j < 16 → tbit (slot 16 R i) j = true → i < n ∧ j < n

theorem Blank.clean {n R : ℕ} (h : Blank n R) : Clean n R :=
  fun i j hi hj => h i j hi (by omega)

theorem Blank.pad {n R i : ℕ} (h : Blank n R) (hn : n ≤ 15) (hi : i<n) :
    slot 16 R i < 2^n := by
  have he : slot 16 R i ≤ 2^n-1 := by
    apply Nat.le_of_testBit
    intro j hj
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
    have hj' : j < 16 := by
      by_contra! hle
      rw [Nat.testBit_lt_two_pow ((slot_lt 16 R i).trans_le (Nat.pow_le_pow_right (by decide) hle))] at hj
      contradiction
    rw [←tbit_eq_testBit] at hj
    exact (h i j (by omega) hj' hj).2
  have := Nat.two_pow_pos n
  omega

theorem Blank.inserted {n R s : ℕ} (h : Blank n R) (hn : n < 15) (hs : s < 2^n) :
    Blank (n+1) (insert n R s) := by
  intro i j hi hj he
  rw [insert_bit _ _ _ _ _ (hs.trans_le (Nat.pow_le_pow_right (by decide) hn.le)) hi hj hn] at he
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at he
  have sl {u : ℕ} (ha : tbit s u = true) : u<n := by
    by_contra! hge
    rw [tbit_eq_testBit,Nat.testBit_lt_two_pow
      (hs.trans_le (Nat.pow_le_pow_right (by decide) hge))] at ha
    contradiction
  rcases he with a|⟨a,b⟩|⟨a,b⟩
  · have := h i j hi hj a
    omega
  · have := sl b
    omega
  · have := sl b
    omega

theorem Blank.last {n R s : ℕ} (h : Blank n R) (hn : n < 15) (hs : s < 2^n) :
    slot 16 (insert n R s) n = s := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · have emp : tbit (slot 16 R n) j = false := by
      rw [Bool.eq_false_iff]
      intro e
      exact (lt_irrefl n) (h n j hn hj e).1
    rw [←tbit_eq_testBit,←tbit_eq_testBit,insert_bit _ _ _ _ _
      (hs.trans_le (Nat.pow_le_pow_right (by decide) hn.le)) hn hj hn,emp]
    have z : tbit s n = false := by rw [tbit_eq_testBit,Nat.testBit_lt_two_pow hs]
    simp [z]
  · have le := not_lt.mp hj
    rw [Nat.testBit_lt_two_pow ((slot_lt 16 _ _).trans_le (Nat.pow_le_pow_right (by decide) le)),
      Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n≤j)))]

noncomputable def queryNew (r : ℕ) (R s : ℕ) :=
  LinkTable.lookup (LinkTable.table r) (count s) (induced R (positions s) (count s)) 0

noncomputable def rowDegrees (n lo s : ℕ) :=
  Nat.land (mask (Nat.add (count s) (Nat.sub 16 n))) (without 127 (mask lo))

noncomputable def rowOk (r n R s : ℕ) : Bool :=
  Nat.blt 0 (Nat.land (LinkTable.degrees (queryNew r R s)) (rowDegrees n 4 s))

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {R : ℕ} {y : Fin 16}

theorem projected (h : Fits x p P) (hR : Matrix P R) (hn : P.n ≤ 14)
    (fresh : ¬Labelled p P.n y) :
    LinkTable.Partial x y (count (maskOf x p P.n y))
      (induced R (positions (maskOf x p P.n y)) (count (maskOf x p P.n y))) 0
      (fun i => p (dig (positions (maskOf x p P.n y)) i)) := by
  let s := maskOf x p P.n y
  have hs : s < 2^P.n := nbCode_lt _ _
  have o := directory (hs.trans_le (Nat.pow_le_pow_right (by decide) hn))
  have small (i : ℕ) (hi : i<count s) := o.lt hs hi
  refine ⟨?_,?_,induced_lt _ _ _,Nat.two_pow_pos _,?_,?_⟩
  · intro i j hi hj e
    exact o.inj _ _ hi hj (h.inj _ _ (small i hi) (small j hj) e)
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun e => fresh ⟨_,small _ hi,e.symm⟩,?_⟩
    rw [real_inner_comm]
    exact (maskOf_spec (small _ hi)).mp (o.mem _ hi)
  · intro i j ij hj
    rw [induced_bit R _ ij hj,adjacency h hR (small _ hj) (small _ (ij.trans hj))]
    exact (Sectors.simple_contacts x).sym _ _
  · intro i hi e
    simp [tbit_eq_testBit] at e

theorem projected_max (h : Fits x p P) (hn : P.n ≤ 14)
    (fresh : ¬Labelled p P.n y) :
    degree x y + (P.n+1) ≤ count (maskOf x p P.n y) + 16 := by
  let s := maskOf x p P.n y
  let old := (range P.n).image p
  let seen := Insert.insert y old
  have hcard : old.card = P.n := by
    unfold old
    rw [card_image_of_injOn,card_range]
    exact fun i hi j hj e => h.inj _ _ (mem_range.mp hi) (mem_range.mp hj) e
  have hy : y ∉ old := fun e => by
    obtain ⟨i,hi,e⟩ := mem_image.mp e
    exact fresh ⟨i,mem_range.mp hi,e⟩
  have hc : seen.card = P.n+1 := by
    unfold seen
    rw [card_insert_of_notMem hy,hcard]
  have hs : s < 2^P.n := nbCode_lt _ _
  have o := directory (hs.trans_le (Nat.pow_le_pow_right (by decide) hn))
  have sub : neighbors x y ∩ seen ⊆ (range (count s)).image (fun i => p (dig (positions s) i)) := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_inter.mp ha
    obtain ⟨_,ne,adj⟩ := mem_filter.mp ha
    have old' := (mem_insert.mp hb).resolve_left ne.symm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp old'
    rw [real_inner_comm] at adj
    obtain ⟨l,hl,e⟩ := o.complete _ ((maskOf_spec (mem_range.mp hj)).mpr adj)
    exact mem_image.mpr ⟨l,mem_range.mpr hl,congrArg p e⟩
  have cap := (card_le_card sub).trans card_image_le
  rw [card_range] at cap
  have sum := card_union_add_card_inter (neighbors x y) seen
  have hu := card_le_univ (neighbors x y ∪ seen)
  rw [Fintype.card_fin] at hu
  change (neighbors x y).card+(P.n+1) ≤ count s+16
  omega

theorem row_ok (hx : Minimum x) (hr : r ≤ 5) (ha : Avoids x (LinkTable.earlier r))
    (h : Fits x p P) (hR : Matrix P R) (hn : P.n ≤ 14) (fresh : ¬Labelled p P.n y) :
    rowOk r P.n R (maskOf x p P.n y) = true := by
  let s := maskOf x p P.n y
  have hp := projected h hR hn fresh
  have e : tbit (LinkTable.degrees (queryNew r R s)) (degree x y) = true :=
    (LinkTable.sound hr (reached_link hx y) ha hp).degree
  obtain ⟨lo,hi⟩ := hx.degrees y
  have hm : degree x y + (P.n+1) ≤ count s + 16 := projected_max h hn fresh
  have hh : tbit (rowDegrees P.n 4 s) (degree x y) = true := by
    change tbit (mask (count s + (16-P.n)) &&& without 127 (mask 4)) _ = true
    rw [tbit_eq_testBit,Nat.testBit_and,Bool.and_eq_true,←tbit_eq_testBit (without _ _),without_bit,
      mask_eq,mask_eq,Nat.testBit_two_pow_sub_one,tbit_eq_testBit (2^4-1),
      Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),decide_eq_false (not_lt.mpr lo)]
    have low : tbit 127 (degree x y) = true := by
      change tbit (2^7-1) _ = true
      rw [tbit_eq_testBit,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
    simp [low]
  rw [rowOk,Nat.blt_eq]
  by_contra! he
  have hz : LinkTable.degrees (queryNew r R s) &&& rowDegrees P.n 4 s = 0 := Nat.eq_zero_of_le_zero he
  have b := congrArg (fun z : ℕ => z.testBit (degree x y)) hz
  change (LinkTable.degrees (queryNew r R s) &&& rowDegrees P.n 4 s).testBit _ = (0:ℕ).testBit _ at b
  rw [Nat.testBit_and,←tbit_eq_testBit,←tbit_eq_testBit,e,hh,Nat.zero_testBit] at b
  contradiction

end N16.Graph.Fan
