module
public import N16.Separation.Net.Curve

/-! # Independent subdivision in the three coordinates -/
set_option maxHeartbeats 1500000
@[expose] public section
namespace N16.Separation.Net
open CAP Finset
noncomputable section

def index (P : Params) (i j k : ℕ) := i + P.size * (j + P.size * k)

def coeff (P : Params) (x : ℕ) (g : Bool) (i j k : ℕ) : ℝ :=
  (slot P.w x ((cond g P.count 0) + index P i j k) : ℝ) - P.bias

def net (P : Params) (x : ℕ) (g : Bool) (u v t : ℝ) : ℝ :=
  bern P.d u fun i => bern P.d v fun j => bern P.d t (coeff P x g i j)

def half (l : Bool) (u : ℝ) : ℝ := cond l (u/2) ((1+u)/2)

variable {P : Params} {x a : ℕ} {u v t : ℝ}

theorem pair_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    i+m*j < m*n := by
  have e := Nat.mul_le_mul_left m hj
  rw [Nat.mul_succ] at e
  omega

theorem index_lt {i j k : ℕ} (hi : i ≤ P.d) (hj : j ≤ P.d) (hk : k ≤ P.d) :
    index P i j k < P.count := by
  change _ < P.size * P.size * P.size
  rw [Nat.mul_assoc]
  exact pair_lt (Nat.lt_succ_iff.mpr hi)
    (pair_lt (Nat.lt_succ_iff.mpr hj) (Nat.lt_succ_iff.mpr hk))

theorem bern_swap (d : ℕ) (u v : ℝ) (f : ℕ → ℕ → ℝ) :
    bern d u (fun i => bern d v (f i)) =
      bern d v (fun j => bern d u fun i => f i j) := by
  simp only [bern,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem roll (P : Params) (x : ℕ) (g : Bool) (u v t : ℝ) :
    net P x g u v t =
      bern P.d v fun j => bern P.d t fun k => bern P.d u fun i => coeff P x g i j k := by
  rw [net,bern_swap P.d u v (fun i j => bern P.d t (coeff P x g i j))]
  exact bern_congr fun j _ => bern_swap P.d u t (fun i => coeff P x g i j)

private theorem transpose (P : Params) (x : ℕ) (g : Bool) (u v t : ℝ) :
    net P x g u v t =
      bern P.d u fun i => bern P.d t fun k => bern P.d v fun j => coeff P x g i j k :=
  bern_congr fun i _ => bern_swap P.d v t (coeff P x g i)

private theorem strip (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    (a r j : ℕ) (l : Bool) (hr : r < P.total/(P.stride a * P.size))
    (hj : j < P.stride a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    bern P.d u (P.line (P.split a l x) a r j) ≤ bern P.d (half l u) (P.line x a r j) := by
  cases l
  · exact Params.line_right hw hr hj hf hu hu'
  · exact Params.line_left hw hr hj hf hu hu'

private theorem row_lt {s : ℕ} (hs : 0 < s) {r n : ℕ} (hr : r < n)
    (ht : n*s = P.total) : r < P.total / s := by
  rw [←ht, Nat.mul_div_cancel _ hs]
  exact hr

theorem net_lower (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    (a : ℕ) (l g : Bool) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    net P (P.split a l x) g u v t ≤
      match a with
      | 0 => net P x g (half l u) v t
      | 1 => net P x g u (half l v) t
      | _ => net P x g u v (half l t) := by
  let f := cond g 1 0
  have ff : f < 2 := by cases g <;> decide
  have hs := P.size_pos
  match a with
  | 0 =>
    rw [roll,roll]
    refine bern_mono hv hv' fun j hj => bern_mono ht ht' fun k hk => ?_
    let r := j+P.size*(k+P.size*f)
    have e (y : ℕ) : (fun i => coeff P y g i j k) = P.line y 0 r 0 := by
      funext i
      unfold coeff Params.line Params.atPos index
      have hh : cond g P.count 0 = f*(P.size*P.size*P.size) := by
        cases g <;> simp [f,Params.count]
      rw [hh]
      congr 3
      change _ = (1*P.size)*r+(1*i+0)
      unfold r
      ring
    rw [e,e]
    refine strip hw hf 0 r 0 l ?_ Nat.one_pos hu hu'
    have rlt : r < P.size * (P.size*2) :=
      pair_lt (Nat.lt_succ_iff.mpr hj) (pair_lt (Nat.lt_succ_iff.mpr hk) ff)
    exact row_lt (Nat.mul_pos (P.stride_pos _) hs) rlt (by
      change _ * (1*P.size) = 2*(P.size*P.size*P.size)
      ring)
  | 1 =>
    change _ ≤ net P x g u (half l v) t
    rw [transpose,transpose P x]
    refine bern_mono hu hu' fun i hi => bern_mono ht ht' fun k hk => ?_
    let r := k+P.size*f
    have e (y : ℕ) : (fun j => coeff P y g i j k) = P.line y 1 r i := by
      funext j
      unfold coeff Params.line Params.atPos index
      have hh : cond g P.count 0 = f*(P.size*P.size*P.size) := by
        cases g <;> simp [f,Params.count]
      rw [hh]
      congr 3
      change _ = (P.size*P.size)*r+(P.size*j+i)
      unfold r
      ring
    rw [e,e]
    refine strip hw hf 1 r i l ?_ (Nat.lt_succ_iff.mpr hi) hv hv'
    have rlt : r < P.size*2 := pair_lt (Nat.lt_succ_iff.mpr hk) ff
    exact row_lt (Nat.mul_pos (P.stride_pos _) hs) rlt (by
      change _ * (P.size*P.size) = 2*(P.size*P.size*P.size)
      ring)
  | a+2 =>
    unfold net
    refine bern_mono hu hu' fun i hi => bern_mono hv hv' fun j hj => ?_
    let m := i+P.size*j
    have e (y : ℕ) : coeff P y g i j = P.line y (a+2) f m := by
      funext k
      unfold coeff Params.line Params.atPos index
      have hh : cond g P.count 0 = f*(P.size*P.size*P.size) := by
        cases g <;> simp [f,Params.count]
      rw [hh]
      congr 3
      change _ = (P.size*P.size*P.size)*f+(P.size*P.size*k+m)
      unfold m
      ring
    rw [e,e]
    refine strip hw hf (a+2) f m l ?_ ?_ ht ht'
    · exact row_lt (Nat.mul_pos (P.stride_pos _) hs) ff rfl
    · exact pair_lt (Nat.lt_succ_iff.mpr hi) (Nat.lt_succ_iff.mpr hj)

end
end N16.Separation.Net
