module
public import N16.Graph.Turbo.Pair

/-! # Check the care mask and the demanded board with one routing network -/
@[expose] public section

namespace N16.Graph.Turbo
open CAP N11.Circ Tail
set_option maxHeartbeats 1500000

def two (x : ℕ) := pair x x
def wide (x d r : ℕ) :=
  hold x fun u => hold r fun q =>
    hold (swap u (two (rows q)) (Nat.mul 16 d)) fun v => swap v (two (cols q)) d

structure Twin (z x y : ℕ) : Prop where
  low : x < 2^256
  packed : z = pair x y

theorem Twin.init (z : ℕ) : Twin z (must z) (care z) := ⟨must_small _,(pair_split z).symm⟩

theorem Twin.step {z x y d r : ℕ} (ht : Twin z x y) (h : good d r = true) (hd : 0 < d) :
    Twin (wide z d r) (layer x d r) (layer y d r) := by
  have hr := inside_rows hd h
  have hc := inside_cols hd h
  have hw := swap_low hr ht.low
  refine ⟨swap_low hc hw,?_⟩
  rw [ht.packed,wide,hold_eq,hold_eq,hold_eq]
  change swap (swap (pair x y) (pair (rows r) (rows r)) (16*d)) (pair (cols r) (cols r)) d = _
  rw [swap_pair hr ht.low,swap_pair hc hw]
  rfl

def together (c w : ℕ) :=
  wide (wide (wide (wide (wide (wide (wide c 1 (slot 16 table1 (slot 8 w 0))) 2
    (slot 16 table2 (slot 8 w 1))) 4 (slot 16 table4 (slot 8 w 2))) 8
    (slot 16 table8 (slot 8 w 3))) 4 (slot 16 table4 (slot 8 w 4))) 2
    (slot 16 table2 (slot 8 w 5))) 1 (slot 16 table1 (slot 8 w 6))

theorem Twin.decoded {z x y : ℕ} (h : Twin z x y) :
    z = pair (Nat.land x (mask 256)) y := by
  have he : x &&& mask 256 = x := by
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h.low]
  change z = pair (x &&& mask 256) y
  rw [he]
  exact h.packed

theorem together_eq (c w : ℕ) : together c w = moved c w := by
  have h : Twin (together c w) (network (must c) w) (network (care c) w) :=
    (((((((Twin.init c).step (good1 w 0) (by decide)).step (good2 w 1) (by decide)).step
      (good4 w 2) (by decide)).step (good8 w 3) (by decide)).step (good4 w 4) (by decide)).step
      (good2 w 5) (by decide)).step (good1 w 6) (by decide)
  exact h.decoded

def move (lib : Library) (t : ℕ) :=
  hold (index t) fun i => hold (lib i) fun x => together x t

theorem move_eq (lib : Library) (t : ℕ) : move lib t = relocate lib t := by
  have hf : together = moved := funext fun a => funext (together_eq a)
  unfold move
  rw [hf]
  rfl

def group (lib : Library) (m x y R t : ℕ) :=
  hold (move lib t) (credit m x y R)

theorem group_eq (lib : Library) (m x y R : ℕ) :
    group lib m x y R = grant lib m x y R := by
  have hf : move lib = relocate lib := funext (move_eq lib)
  unfold group
  rw [hf]
  rfl

def sum (lib : Library) (m x y R data : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Nat.lor z (hold (slot 73 data i) (group lib m x y R)))

theorem sum_eq (lib : Library) (m x y R data count : ℕ) :
    sum lib m x y R data count = total lib m x y R data count := by
  unfold sum
  rw [group_eq]
  rfl

def test (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :=
  force (targetsFast P R M T n masks) fun w =>
    cond (Nat.beq w 0) true
      (force (size n) fun m => force (left n masks) fun x => force (right n masks) fun y =>
       Nat.beq (Nat.land w (sum lib m x y R data count)) w)

theorem agree_test (lib : Library) (P : Patch) (R M T n masks count data : ℕ) :
    test lib P R M T n masks count data = fastCheck lib P R M T n masks count data := by
  rw [←test_eq]
  have hf : sum lib = total lib := funext fun a => funext fun b => funext fun c =>
    funext fun d => funext fun e => funext (sum_eq lib a b c d e)
  unfold test
  rw [hf]
  rfl

#print axioms agree_test
end N16.Graph.Turbo


