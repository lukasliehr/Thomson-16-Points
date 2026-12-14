module
public import N16.Graph.Tail.Present
public import N16.Separation.Net.Digits

/-!
# All pairs of permitted projections in one array

Place the list of masks in two periodic arrays with periods m and
m+1. The second array has one padding entry. Every ordered pair of
projections occurs at a common index in the first m(m+1) entries.
This avoids building any list of pairs during kernel reduction.
-/

@[expose] public section

namespace N16.Graph.Tail
open N11.Circ N16.Cover CAP

def tile (w n x : Nat) := Nat.mul (Nat.land x (mask w)) (ones w n)

def size (n : Nat) := Nat.mul n (Nat.succ n)

def left (n x : Nat) := tile (Nat.mul 16 n) (Nat.succ n) x

def right (n x : Nat) := tile (Nat.mul 16 (Nat.succ n)) n x

theorem read_tile {w n x j i : ℕ} (hw : 0 < w) (hj : j < n) (hi : i < w) :
    slot 16 (tile (16*w) n x) (w*j+i) = slot 16 x i := by
  let W := 16*w
  have hW : 0 < W := Nat.mul_pos (by decide) hw
  have eq : slot W (tile W n x) j = x % 2^W := by
    change slot W ((x &&& mask W) * ones W n) j = _
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,ones_eq _ _ hW,← packSum_const]
    exact slot_packSum _ _ _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) j hj
  have nested (y : ℕ) : slot 16 (slot W y j) i = slot 16 y (w*j+i) := by
    rw [slot_eq W]
    unfold W
    rw [slot_mod 16 _ w i hi,Nat.mul_assoc,slot_div]
  rw [← nested,eq]
  exact slot_mod _ _ _ _ hi

theorem all_pairs {i j n : ℕ} (x : ℕ) (hi : i < n) (hj : j < n) :
    ∃ k < size n, slot 16 (left n x) k = slot 16 x i ∧
                  slot 16 (right n x) k = slot 16 x j := by
  obtain ⟨a,b,ha,hb,e⟩ :
      ∃ a b : ℕ, a < n+1 ∧ b < n ∧ n*a+i = (n+1)*b+j := by
    rcases le_total j i with h|h
    · exact ⟨i-j,i-j,by omega,by omega,by rw [add_mul,one_mul]; omega⟩
    · by_cases he : i = j
      · exact ⟨0,0,by omega,by omega,by simp [he]⟩
      · refine ⟨n-(j-i)+1,n-(j-i),by omega,by omega,?_⟩
        rw [mul_add,add_mul,mul_one,one_mul]
        omega
  have hn : 0 < n := by omega
  refine ⟨n*a+i,?_,read_tile hn ha hi,?_⟩
  · have := Nat.mul_le_mul_left n (show a+1 ≤ n+1 by omega)
    rw [mul_add,mul_one] at this
    change n*a+i < n*(n+1)
    omega
  · rw [e]
    exact read_tile (Nat.succ_pos _) hb (by omega)

def full (P : Patch) (a b : ℕ) (e : Bool) : Adj := fun i j =>
  if i = j then false else
  if i.val < 14 then
    if j.val < 14 then adjG P.edges i j else if j.val = 14 then tbit a i else tbit b i
  else if j.val < 14 then if i.val = 14 then tbit a j else tbit b j
  else e

variable {A : Adj} {P : Patch} {p : Equiv.Perm (Fin 16)} {n m : ℕ}

theorem completion (diag : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i)
    (h : Present A p P n m) (hp : P.n = 14) :
    ∃ k < size n, ∃ e, ∀ i j : Fin 16,
      full P (slot 16 (left n m) k) (slot 16 (right n m) k) e i j = A (p i) (p j) := by
  obtain ⟨hi,hj⟩ := h
  rw [hp] at hi hj
  obtain ⟨s,hs,es⟩ := hj 14 (by decide)
  obtain ⟨t,ht,et⟩ := hj 15 (by decide)
  obtain ⟨k,hk,h₁,h₂⟩ := all_pairs m hs ht
  refine ⟨k,hk,A (p 14) (p 15),?_⟩
  intro i j
  rw [h₁,h₂]
  by_cases ne : i = j
  · simp [full,ne,diag]
  unfold full
  rw [if_neg ne]
  by_cases a : i.val < 14
  · rw [if_pos a]
    by_cases b : j.val < 14
    · exact (if_pos b).trans (hi i j a b ne)
    · rw [if_neg b]
      rcases (show j = 14 ∨ j = 15 by omega) with rfl|rfl
      · exact es i a
      · exact et i a
  · rw [if_neg a]
    by_cases b : j.val < 14
    · rw [if_pos b,sym]
      rcases (show i = 14 ∨ i = 15 by omega) with rfl|rfl
      · exact es j b
      · exact et j b
    · rw [if_neg b]
      rcases (show i = 14 ∧ j = 15 ∨ i = 15 ∧ j = 14 by omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact sym _ _

#print axioms completion
end N16.Graph.Tail

