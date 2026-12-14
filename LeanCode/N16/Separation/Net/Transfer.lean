module
public import N16.Separation.Net.Binomial
public import N16.Separation.Net.Sound

/-! # Evaluation of degree-elevated nets on the unit cube -/
set_option maxHeartbeats 1300000
@[expose] public section
namespace N16.Separation.Net.Elevate
open CAP Finset
noncomputable section

def atom (n : ℕ) (u v t : ℝ) (p : Cell) :=
  u^p.2.2 * (1-u)^(n-p.2.2) * (v^p.2.1 * (1-v)^(n-p.2.1)) * (t^p.1 * (1-t)^(n-p.1))

def decode (P : Params) (z : ℕ) : Cell :=
  (z/P.size/P.size, z/P.size%P.size, z%P.size)

def sumCell (z : Cell × Cell) : Cell :=
  (z.1.1 + z.2.1, z.1.2.1 + z.2.2.1, z.1.2.2 + z.2.2.2)

variable {P Q : Params} {p q : Cell}

theorem decode_index (hp : p ∈ cells P.d) :
    decode P (cellIndex P p) = p := by
  obtain ⟨k,j,i⟩ := mem_cells.mp hp
  have ii : p.2.2 < P.size := Nat.lt_succ_iff.mpr i
  have jj : p.2.1 < P.size := Nat.lt_succ_iff.mpr j
  simp only [decode,cellIndex,index,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ii,
    Nat.add_mul_div_left _ _ P.size_pos, Nat.div_eq_of_lt ii,zero_add,Nat.mod_eq_of_lt jj,
    Nat.div_eq_of_lt jj]

theorem sum_mem (h : Q.d ≤ P.d) (hp : p ∈ cells Q.d) (hq : q ∈ cells (P.d-Q.d)) :
    sumCell (p,q) ∈ cells P.d := by
  simp only [mem_cells,sumCell] at hp hq ⊢
  omega

theorem atom_add (h : Q.d ≤ P.d) (hp : p ∈ cells Q.d) (hq : q ∈ cells (P.d-Q.d))
    (u v t : ℝ) :
    atom P.d u v t (sumCell (p,q)) = atom Q.d u v t p * atom (P.d-Q.d) u v t q := by
  obtain ⟨a,b,c⟩ := mem_cells.mp hp
  obtain ⟨d,e,f⟩ := mem_cells.mp hq
  simp only [atom,sumCell]
  rw [show P.d-(p.2.2+q.2.2)=(Q.d-p.2.2)+(P.d-Q.d-q.2.2) by omega,
      show P.d-(p.2.1+q.2.1)=(Q.d-p.2.1)+(P.d-Q.d-q.2.1) by omega,
      show P.d-(p.1+q.1)=(Q.d-p.1)+(P.d-Q.d-q.1) by omega]
  simp only [pow_add]
  ring

private theorem wsum (n : ℕ) (u : ℝ) : ∑ i ∈ range (n+1), weight n u i = 1 := by
  have h := add_pow u (1-u) n
  rw [show u+(1-u)=1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun i _ => by unfold weight;ring

theorem atom_sum (d : ℕ) (u v t : ℝ) :
    ∑ p ∈ cells d, (multi d p : ℝ) * atom d u v t p = 1 := by
  have e (p : Cell) : (multi d p : ℝ) * atom d u v t p =
      weight d t p.1 * (weight d v p.2.1 * weight d u p.2.2) := by
    unfold multi atom weight
    push_cast
    ring
  simp only [e,cells,sum_product,←mul_sum,wsum,mul_one]

theorem mass_value (P : Params) (x : ℕ) (g : Bool) (u v t : ℝ) :
    ∑ p ∈ cells P.d, (mass P x g p : ℝ) * atom P.d u v t p =
      net P x g u v t + P.bias := by
  have e (p : Cell) : ((mass P x g p : ℝ) * atom P.d u v t p) =
      weight P.d t p.1 * (weight P.d v p.2.1 *
        (weight P.d u p.2.2 * coeff P x g p.2.2 p.2.1 p.1)) +
      (P.bias:ℝ) * ((multi P.d p : ℝ) * atom P.d u v t p) := by
    unfold mass digit multi cellIndex coeff atom weight
    push_cast
    ring
  simp only [e,sum_add_distrib,←mul_sum,atom_sum,mul_one]
  congr 1
  simp only [cells,sum_product,←mul_sum]
  have h : net P x g u v t =
      bern P.d t fun k => bern P.d v fun j => bern P.d u fun i => coeff P x g i j k := by
    have e' : net P x g u v t =
        bern P.d u fun i => bern P.d t fun k => bern P.d v fun j => coeff P x g i j k :=
      bern_congr fun i _ => bern_swap P.d v t (coeff P x g i)
    rw [e',bern_swap P.d u t (fun i k => bern P.d v fun j => coeff P x g i j k)]
    exact bern_congr fun k _ => bern_swap P.d u v (fun i j => coeff P x g i j k)
  exact h.symm

def evalAt (P : Params) (u v t : ℝ) (s : ℕ) := atom P.d u v t (decode P s)

theorem basic (P : Params) (x : ℕ) (g : Bool) (u v t : ℝ) :
    value (cells P.d) (mass P x g) (cellIndex P) (evalAt P u v t) =
      net P x g u v t + P.bias := by
  rw [← mass_value]
  exact sum_congr rfl fun p hp => by simp [evalAt,decode_index hp]

def moreCells (P Q : Params) := cells Q.d ×ˢ cells (P.d-Q.d)

def extended (P Q : Params) (y : ℕ) (g : Bool) (z : Cell × Cell) :=
  mass Q y g z.1 * multi (P.d-Q.d) z.2

theorem lifted (h : Q.d ≤ P.d) (y : ℕ) (g : Bool) (u v t : ℝ) :
    value (moreCells P Q) (extended P Q y g) (cellIndex P ∘ sumCell) (evalAt P u v t) =
      net Q y g u v t + Q.bias := by
  rw [←mass_value,←mul_one (∑ p ∈ cells Q.d, _), ← atom_sum (P.d-Q.d) u v t]
  unfold value moreCells
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  simp only [Function.comp_apply,evalAt,decode_index (sum_mem h hp hq),atom_add h hp hq,
    extended,Nat.cast_mul]
  ring

theorem lift_code (P Q : Params) (y w : ℕ) (g : Bool) :
    encode w (moreCells P Q) (extended P Q y g) (cellIndex P ∘ sumCell) =
      array Q w P.size y g * factor w P.size (P.d-Q.d) := by
  rw [array_eq,factor_eq]
  unfold encode moreCells
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hi : cellIndex P (sumCell (p,q)) = cellIndex P p + cellIndex P q := by
    simp only [cellIndex,index,sumCell]
    ring
  simp only [extended,Function.comp_apply,hi,Nat.mul_add,pow_add]
  ring

theorem ext_mass (P Q : Params) (y : ℕ) (g : Bool) :
    ∑ z ∈ moreCells P Q, extended P Q y g z =
      (∑ p ∈ cells Q.d, mass Q y g p) * 2^(3*(P.d-Q.d)) := by
  simp only [moreCells,extended,sum_product,←mul_sum,multi_sum,←sum_mul]

end
end N16.Separation.Net.Elevate
