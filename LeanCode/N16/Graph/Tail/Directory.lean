module
public import N16.Graph.Tail.Card

/-! # Certified lookup tables of graph masks -/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ CAP N16.Cover N16.Separation.Net

def merge (n : ℕ) (u v : Library) : Library := fun i =>
  cond (Nat.blt i n) (u i) (v i)

def leaf (lo len data : ℕ) : Library := fun i =>
  cond (Nat.ble lo i && Nat.blt i (Nat.add lo len))
    (slot 512 data (Nat.sub i lo)) 1

noncomputable def certifiedList (data : ℕ) : List Patch → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih i => certified p (slot 512 data i) && ih (Nat.succ i))

variable {A : Adj} {catalogue other : List ℕ} {u v : Library} {data n lo : ℕ}

theorem merge_valid (n : ℕ) (hu : Valid A catalogue u) (hv : Valid A catalogue v) :
    Valid A catalogue (merge n u v) := by
  intro i
  unfold merge
  cases Nat.blt i n
  · exact hv i
  · exact hu i

theorem Valid.lift (h : Valid A [] u) (other : List ℕ) : Valid A other u := by
  intro i x p e hc
  obtain ⟨_,_,hd,_⟩ := h i x p e hc
  simp at hd

theorem certified_at {ps : List Patch} {i j : ℕ} (h : certifiedList data ps i = true)
    (hj : j < ps.length) : ∃ P ∈ ps, certified P (slot 512 data (i+j)) = true := by
  induction ps generalizing i j with
  | nil => simp at hj
  | cons P ps ih =>
    change (certified P (slot 512 data i) && certifiedList data ps (i+1)) = true at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => exact ⟨P,List.mem_cons_self,h.1⟩
    | succ j =>
      obtain ⟨Q,hq,e⟩ := ih h.2 (by simpa using hj : j < ps.length)
      exact ⟨Q,List.mem_cons_of_mem _ hq,by rwa [show i+j.succ=i+1+j by omega]⟩

theorem leaf_valid {ps : List Patch} (lo n : ℕ) (he : ps.length = n)
    (hc : certifiedList data ps 0 = true) (h : Free A ps) :
    Valid A catalogue (leaf lo n data) := by
  intro i
  unfold leaf
  cases b : Nat.ble lo i && Nat.blt i (Nat.add lo n) with
  | false => exact never _ _
  | true =>
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.add_eq] at b
    obtain ⟨P,hp,c⟩ := certified_at hc (j := i-lo) (by omega)
    rw [zero_add] at c
    exact excluded_safe _ c (h _ hp)

def reverseRows (key : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Nat.add z (Nat.shiftLeft (slot 16 key (Nat.sub 15 i)) (Nat.mul 16 i)))

def whole (key : ℕ) :=
  Nat.lor (reverseRows key 16) (Nat.shiftLeft (mask 256) 256)

theorem reversed (key n : ℕ) :
    reverseRows key n = packSum 16 n (fun i => slot 16 key (15-i)) := by
  induction n with
  | zero => simp [reverseRows]
  | succ n ih =>
    change reverseRows key n + (slot 16 key (15-n) <<< (16*n)) = _
    rw [ih,Nat.shiftLeft_eq]
    exact (Finset.sum_range_succ _ _).symm

theorem whole_known (key : ℕ) : known key (whole key) = true := by
  have sm : reverseRows key 16 < 2^256 := by
    rw [reversed]
    exact packSum_lt 16 16 _ fun _ _ => slot_lt _ _ _
  have top : care (whole key) = mask 256 := by
    change (reverseRows key 16 ||| (mask 256 <<< 256)) >>> 256 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.or_div_two_pow,Nat.div_eq_of_lt sm,
      Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.zero_or]
  have low : must (whole key) = reverseRows key 16 := by
    change (reverseRows key 16 ||| (mask 256 <<< 256)) &&& mask 256 = _
    rw [mask_eq 256,Nat.and_two_pow_sub_one_eq_mod,Nat.or_mod_two_pow,Nat.mod_eq_of_lt sm,
      Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.or_zero]
  rw [known,Bool.and_eq_true,top,every_iff,low,reversed]
  refine ⟨Nat.beq_eq.mpr rfl,fun i hi => Nat.beq_eq.mpr ?_⟩
  exact slot_packSum 16 16 _ (fun _ _ => slot_lt _ _ _) i hi

def direct (cs : List Chunk) (i : ℕ) :=
  let j := Nat.div i 64
  let k := Nat.mod i 64
  match cs[j]? with
  | none => 1
  | some c => cond (Nat.blt k c.1) (whole (entry c k)) 1

theorem direct_safe {cs : List Chunk} (h : ∀ k ∈ keys cs, k ∈ catalogue) (i : ℕ) :
    Safe A catalogue (direct cs i) := by
  unfold direct
  dsimp only
  cases eq : cs[Nat.div i 64]? with
  | none => exact never _ _
  | some c =>
    change Safe A catalogue (cond (Nat.blt (Nat.mod i 64) c.1) (whole (entry c (Nat.mod i 64))) 1)
    cases b : Nat.blt (Nat.mod i 64) c.1 with
    | false => exact never _ _
    | true =>
      have he : entry c (Nat.mod i 64) ∈ keys cs :=
        List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? eq,List.mem_map.mpr
          ⟨_,List.mem_range.mpr (Nat.blt_eq.mp b),rfl⟩⟩
      exact known_safe (h _ he) (whole_known _)

#print axioms direct_safe
end N16.Graph.Tail
