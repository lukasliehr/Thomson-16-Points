module
public import N16.Triples.Star
public import N16.Triples.Counts

/-! # The real inequalities on the four triangle types -/
@[expose] public section
namespace N16.Triples.Statistics
open N11.Circ
open N16.Separation (Expr)
set_option maxHeartbeats 2000000
noncomputable section

def zone (tight : Bool) (a : ℕ) : Zone :=
  if a = 0 then .far else if tight then .tight else .edge

def h (s : Statistics) (a : ℕ) (u : ℝ) :=
  (s.radial a).lower.real u

def k (s : Statistics) (a b : ℕ) (u v t r w : ℝ) :=
  rootVal s.modes (s.radial a) (s.radial b) a b u v t r w

def fixed (s : Statistics) (a : ℕ) (u t : ℝ) :=
  (s.h a u - 2*kernel s.modes a a u u t t 1 -
    2*(Legendre.kernel s.Z 0 0 t/2^96))/14

def payment (s : Statistics) (j a : ℕ) (u t : ℝ) :=
  s.fixed a u t -
  (((j-a:ℕ):ℝ)-((2*(4-a):ℕ):ℝ)/14)*squares (s.lower a) u -
  (((2*(6-a):ℕ):ℝ)/14-((j-a:ℕ):ℝ))*squares (s.upper a) u -
  (2/14-(if j-a=2 then (1:ℝ) else 0))*squares (s.shared a) u

def due (s : Statistics) (j : ℕ) :=
  unit s.C - unit s.D / 560 - unit s.A*j/14 -
  unit s.B*(if j=3 then (1:ℝ) else 0) - unit s.G * (pairs j:ℝ)

theorem due_val (s : Statistics) (j : ℕ) (x y z : ℝ) :
    (s.target j).val x y z = s.due j := by
  simp only [target,Fr.val_sub,Fr.val_mul,Fr.val_nat,
    Fr.val_div x y z _ (by decide : 0 < 560),Fr.val_div x y z _ (by decide : 0 < 14),val_signed,due]
  by_cases hj : j=3
  · subst j
    simp
    <;> ring
  · have hb : Nat.beq j 3 = false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq]; exact hj
    simp [hb,hj]
    <;> ring

theorem payment_val (s : Statistics) (j : ℕ) (a : Arg) (x y z : ℝ) :
    (s.share j a).val x y z = s.payment j a.label (a.arg.value x y z) (a.dot.val x y z) := by
  simp only [share,Fr.val_sub,Fr.val_mul,Fr.val_nat,Fr.val_div x y z _ (by decide : 0 < 14),
    series_val,rooted_val,Fr.val_one,twiceZ_val,multiplier_val,payment,fixed,h,Nat.sub_eq,
    Nat.mul_eq,Nat.cast_ofNat]
  cases e : Nat.beq (j - a.label) 2
  · have ne : j-a.label ≠ 2 := by rw [Ne,←Nat.beq_eq,e];decide
    simp [ne]
  · have he := Nat.eq_of_beq_eq_true e
    simp [he]

def balance (s : Statistics) (j a b c : ℕ) (u v w x y z : ℝ) :=
  s.payment j a u x + s.payment j b v y + s.payment j c w z +
    s.k a b u v x y z + s.k b c v w y z x + s.k c a w u z x y - s.due j

theorem balance_val (s : Statistics) (j : ℕ) (a b c : Arg) (x y z : ℝ) :
    (s.triple j a b c).val x y z =
    s.balance j a.label b.label c.label (a.arg.value x y z) (b.arg.value x y z) (c.arg.value x y z)
      (a.dot.val x y z) (b.dot.val x y z) (c.dot.val x y z) := by
  simp only [triple,Fr.val_sub,Fr.val_add,payment_val,root,rootVal_eq,due_val,balance,k]

def Line (s : Statistics) (tight : Bool) (a b c : ℕ) : Prop :=
  ∀ x y z : ℝ, (zone tight a).Contains x → (zone tight b).Contains y →
    (zone tight c).Contains z → 0 ≤ det x y z →
    0 ≤ s.balance (a+b+c) a b c ((zone tight a).norm x) ((zone tight b).norm y)
      ((zone tight c).norm z) x y z

theorem line_of_check {s : Statistics} {tight : Bool} {a b c : ℕ}
    (h : ∀ x y z : ℝ, (zone tight a).Contains x → (zone tight b).Contains y →
      (zone tight c).Contains z → 0 ≤ det x y z →
      0 ≤ (s.triple (a+b+c) (input (zone tight a) a .u) (input (zone tight b) b .v)
        (input (zone tight c) c .t)).val ((zone tight a).norm x) ((zone tight b).norm y)
          ((zone tight c).norm z)) : s.Line tight a b c := by
  intro x y z ha hb hc hd
  have e := h _ _ _ ha hb hc hd
  rw [balance_val,input_val,input_val,input_val] at e
  simp only [input,Expr.value,Zone.invert] at e
  exact e

theorem Line.swap {s : Statistics} {t : Bool} {a b c : ℕ} (h : s.Line t a b c) :
    s.Line t b a c := by
  intro x y z hx hy hz hd
  have e := h y x z hy hx hz (by unfold det at *; linarith)
  unfold balance k at *
  rw [Nat.add_comm b a,rootVal_symm s.modes (s.radial b) (s.radial a) b a,
    rootVal_symm s.modes (s.radial a) (s.radial c) a c,
    rootVal_symm s.modes (s.radial c) (s.radial b) c b]
  linarith only [e]

theorem Line.cycle {s : Statistics} {t : Bool} {a b c : ℕ} (h : s.Line t a b c) :
    s.Line t b c a := by
  intro x y z hx hy hz hd
  have e := h z x y hz hx hy (by unfold det at *; linarith)
  unfold balance at *
  rw [show b+c+a=a+b+c by omega]
  linarith only [e]

structure Checked (s : Statistics) (t : Bool) : Prop where
  zero : s.Line t 0 0 0
  one : s.Line t 0 0 1
  two : s.Line t 0 1 1
  three : s.Line t 1 1 1

theorem Checked.line {s : Statistics} {t : Bool} (h : s.Checked t)
    (a b c : Bool) : s.Line t a.toNat b.toNat c.toNat := by
  cases a <;> cases b <;> cases c
  · exact h.zero
  · exact h.one
  · exact h.one.cycle
  · exact h.two
  · exact h.one.cycle.cycle
  · exact h.two.cycle.cycle
  · exact h.two.cycle
  · exact h.three

end
end N16.Triples.Statistics
