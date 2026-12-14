module
public import N16.Separation.Net.Compare

/-! # Exact expansion of the stored control points -/
set_option maxHeartbeats 1300000
@[expose] public section
namespace N16.Separation.Net.Elevate
open CAP Finset

abbrev Cell := ℕ × ℕ × ℕ

def cells (n : ℕ) := range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))

def cellIndex (P : Params) (p : Cell) := index P p.2.2 p.2.1 p.1

def multi (n : ℕ) (p : Cell) := n.choose p.1 * n.choose p.2.1 * n.choose p.2.2

def digit (Q : Params) (x : ℕ) (g : Bool) (p : Cell) :=
  slot Q.w x ((cond g Q.count 0)+cellIndex Q p)

def mass (Q : Params) (x : ℕ) (g : Bool) (p : Cell) :=
  multi Q.d p * digit Q x g p

theorem mem_cells {n : ℕ} {p : Cell} :
    p ∈ cells n ↔ p.1 ≤ n ∧ p.2.1 ≤ n ∧ p.2.2 ≤ n := by
  simp only [cells,mem_product,mem_range,Nat.lt_succ_iff]

theorem cell_lt {P : Params} {p : Cell} (hp : p ∈ cells P.d) :
    cellIndex P p < P.count := by
  obtain ⟨k,j,i⟩ := mem_cells.mp hp
  exact index_lt i j k

private theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ,←ih,mul_comm]
    rfl

private theorem bin_eq {n i : ℕ} (hi : i ≤ n) : bin n i = n.choose i := by
  rw [Nat.choose_eq_factorial_div_factorial hi]
  unfold bin
  simp only [fact_eq]
  rfl

theorem line_eq (n s : ℕ) (f : ℕ → ℕ) :
    line n s f = ∑ i ∈ range (n+1), n.choose i * 2^(s*i) * f i := by
  have aux (m : ℕ) (hm : m ≤ n+1) :
      Nat.rec (motive := fun _ => Nat) 0 (fun i a => Nat.add a
        (Nat.shiftLeft (Nat.mul (bin n i) (f i)) (Nat.mul s i))) m =
          ∑ i ∈ range m, n.choose i * 2^(s*i) * f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,←ih (by omega)]
      refine congrArg (fun z => Nat.add (Nat.rec (motive := fun _ => Nat) 0 (fun i a => Nat.add a
        (Nat.shiftLeft (Nat.mul (bin n i) (f i)) (Nat.mul s i))) m) z) ?_
      change (bin n m * f m) <<< (s*m) = _
      rw [bin_eq (by omega),Nat.shiftLeft_eq]
      ring
  exact aux _ le_rfl

theorem digit_eq (Q : Params) (x : ℕ) (g : Bool) (i j k : ℕ)
    (hi : i ≤ Q.d) (hj : j ≤ Q.d) (hk : k ≤ Q.d) :
    slot Q.w (slot (Q.w*Q.size) (slot (Q.w*Q.size*Q.size)
      (slot Q.bits x (cond g 1 0)) k) j) i = digit Q x g (k,j,i) := by
  have a : i < Q.size := Nat.lt_succ_iff.mpr hi
  have b : j < Q.size := Nat.lt_succ_iff.mpr hj
  rw [←slot_nest _ _ _ _ _ a,Nat.mul_assoc Q.w,←slot_nest]
  · have eq : Q.size*Q.size*k+(Q.size*j+i) = index Q i j k := by unfold index;ring
    rw [eq]
    have he : Q.bits = Q.w*Q.count := rfl
    rw [he,←slot_nest _ Q.count _ _ _ (index_lt hi hj hk)]
    unfold digit cellIndex
    cases g <;> simp
  · rw [add_comm]
    exact pair_lt a b

theorem array_eq (P Q : Params) (w x : ℕ) (g : Bool) :
    array Q w P.size x g = encode w (cells Q.d) (mass Q x g) (cellIndex P) := by
  unfold array plane encode cells
  simp only [line_eq, sum_product,mul_sum,Nat.mul_eq]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have h := digit_eq Q x g i j k (Nat.lt_succ_iff.mp (mem_range.mp hi))
    (Nat.lt_succ_iff.mp (mem_range.mp hj)) (Nat.lt_succ_iff.mp (mem_range.mp hk))
  change Q.d.choose k * 2^(w*P.size*P.size*k) *
    (Q.d.choose j * 2^(w*P.size*j) * (Q.d.choose i * 2^(w*i) * _)) = _
  rw [h]
  have e : w*cellIndex P (k,j,i) = w*P.size*P.size*k+(w*P.size*j+w*i) := by
    simp only [cellIndex,index];ring
  rw [e,pow_add,pow_add]
  simp only [mass,multi]
  ring

private theorem power_eq (s n : ℕ) :
    power s n = ∑ i ∈ range (n+1), n.choose i * 2^(s*i) := by
  change (1+(1 <<< s))^n = _
  rw [Nat.one_shiftLeft,add_comm,add_pow]
  simp only [one_pow,mul_one,Nat.cast_id,pow_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem factor_eq (P : Params) (w n : ℕ) :
    factor w P.size n = encode w (cells n) (multi n) (cellIndex P) := by
  change power w n * (power (w*P.size) n * power (w*P.size*P.size) n) = _
  simp only [encode,cells,power_eq,sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have e : w*cellIndex P (k,j,i) = w*P.size*P.size*k+(w*P.size*j+w*i) := by
    simp only [cellIndex,index];ring
  rw [e,pow_add,pow_add]
  simp only [multi]
  ring

theorem multi_sum (d : ℕ) : ∑ p ∈ cells d, multi d p = 2^(3*d) := by
  simp only [cells, multi, sum_product, ←mul_sum]
  simp only [Nat.sum_range_choose,←sum_mul,←mul_sum]
  rw [show 3*d=d+d+d by omega,pow_add,pow_add]

theorem mass_le (Q : Params) (x : ℕ) (g : Bool) :
    ∑ p ∈ cells Q.d, mass Q x g p ≤ 2^(3*Q.d) * 2^Q.w := by
  rw [←multi_sum,sum_mul]
  exact sum_le_sum fun p _ => Nat.mul_le_mul_left _ (slot_lt _ _ _).le

end N16.Separation.Net.Elevate
