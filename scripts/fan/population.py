"""Generate one accepted row mask for each possible prefix length."""
from pathlib import Path
src=Path(__file__).resolve().parents[2]
s='''module
public import N16.Graph.Fan.Positions
import CAPNumeral.Hex
/-! # The row-size filter for a point outside the current patch -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ N16.Cover
'''
for n in range(11,15):
    m=sum(1<<j for j in range(1<<n) if n-11<=j.bit_count()<=6)
    s+=f'noncomputable def allowed{n} : Nat := hex% "{m:x}"\n'
s+='''
noncomputable def room (n : ℕ) :=
  cond (Nat.beq n 11) allowed11
    (cond (Nat.beq n 12) allowed12 (cond (Nat.beq n 13) allowed13 allowed14))

noncomputable def rowSize (n m : ℕ) : Bool :=
  !(Nat.ble (count m) 6 && Nat.ble n (Nat.add (count m) 11)) || tbit (room n) m

noncomputable def chunk (n j : ℕ) : Bool :=
  every (fun i => rowSize n (Nat.add (Nat.mul 512 j) i)) 512
'''
for n in range(11,15):
    for i in range(1<<(n-9)):
        s+=f'theorem size{n}_{i} : chunk {n} {i} = true := by decide +kernel\n'
    s+=f'theorem size{n} (i : ℕ) (h : i < {1<<(n-9)}) : chunk {n} i = true := by\n  interval_cases i\n'
    for i in range(1<<(n-9)):
        s+=f'  · exact size{n}_{i}\n'
s+='''
theorem room_accept {n m : ℕ} (hn : 11 ≤ n) (hu : n ≤ 14)
    (hm : m < pow n) (hlt : count m ≤ 6) (hd : n ≤ count m + 11) : tbit (room n) m = true := by
  have ht : chunk n (m/512) = true := by
    rw [pow_eq] at hm
    interval_cases n
    · exact size11 _ (by omega)
    · exact size12 _ (by omega)
    · exact size13 _ (by omega)
    · exact size14 _ (by omega)
  have he := (every_iff _ _).mp ht (m%512) (by omega)
  change rowSize n (512*(m/512)+m%512) = true at he
  rw [Nat.div_add_mod,rowSize,Nat.ble_eq_true_of_le hlt,Nat.ble_eq_true_of_le hd] at he
  exact he

end N16.Graph.Fan
'''
(src/'Certificates/Fan/Population.lean').write_text(s)
