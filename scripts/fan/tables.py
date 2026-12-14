"""Generate and certify the bit-position directory used by projection checks."""
from pathlib import Path
src=Path(__file__).resolve().parents[2]
def offsets(n):
    v=0
    for s in range(128):
        b=sum((i+n)<<(4*j) for j,i in enumerate(i for i in range(7) if s>>i&1))
        v|=((b<<4)|s.bit_count())<<(32*s)
    return v
if __name__=='__main__':
    text='''module
public import N11.ParallelResearch1.Circ.EnumKernel
public import N16.Cover.Kernel
import CAPNumeral.Hex
/-! # Lookup for the positions of set bits in a 14-bit vector -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP N16.Cover

noncomputable def lowerTable : Nat := hex% "'''+f'{offsets(0):x}'+'''"
noncomputable def upperTable : Nat := hex% "'''+f'{offsets(7):x}'+'''"

noncomputable def info (s : Nat) : Nat :=
  let a := slot 32 lowerTable (Nat.land s 127)
  let b := slot 32 upperTable (Nat.shiftRight s 7)
  Nat.add a (Nat.add (Nat.land b 15) (Nat.shiftLeft (Nat.land b 4294967280)
    (Nat.mul 4 (Nat.land a 15))))

noncomputable def count (s : Nat) := Nat.land (info s) 15
noncomputable def positions (s : Nat) := Nat.shiftRight (info s) 4

noncomputable def unionBits (x : Nat) : Nat → Nat :=
  Nat.rec 0 fun i r => Nat.lor r (Nat.shiftLeft 1 (dig x i))

noncomputable def checkOrder (s : Nat) : Bool :=
  let x := positions s
  let d := count s
  Nat.beq (unionBits x d) s &&
    every (fun i => Nat.blt (dig x i) (dig x (Nat.succ i))) (Nat.pred d)

noncomputable def pagesOk (j : Nat) : Bool :=
  every (fun i => checkOrder (Nat.add (Nat.mul 256 j) i)) 256
'''
    for i in range(64):
        text+=f'theorem checked{i} : pagesOk {i} = true := by decide +kernel\n'
    text+='end N16.Graph.Fan\n'
    (src/'Certificates/Fan/Positions.lean').write_text(text)
