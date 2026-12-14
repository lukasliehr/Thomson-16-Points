"""Generate the orbit table and a proof from two generators, in certificate order."""
from itertools import product
from competitor import order,ROOT,reference
from collections import deque
labels=[]
for base in ['ddd','abc','cab','bca']:
    for signs in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]:
        labels.append(tuple(('-'if s<0 else '')+k for k,s in zip(base,signs)))
labels=[labels[i]for i in order]
def neg(a):return a[1:]if a.startswith('-')else '-'+a
flip=[labels.index((a,neg(b),neg(c)))for a,b,c in labels]
cyc=[labels.index((c,a,b))for a,b,c in labels]
def arr(x):return '!['+', '.join(map(str,x))+']'
def table(prefix):return '!['+',\n    '.join(prefix+'['+', '.join(r)+']'for r in labels)+']'
def perm(name,img):
    return f'''def {name} : Equiv.Perm (Fin {len(img)}) where
  toFun := {arr(img)}
  invFun := {arr([img.index(i)for i in range(len(img))])}
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

'''
s='''module
public import N16.Analytic.Symmetry
public import N16.Analytic.Main
public import Mathlib.Tactic.FinCases

/-! # Tetrahedral orbit, in the labeling used for the inner box -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
@[expose] public section
namespace N16
open Analytic LData Local

noncomputable def shape (d a b c : ℝ) : Rows :=
  '''+table('!')+'''

noncomputable def tetra (a b c : ℝ) : Family :=
  toE (shape (Real.sqrt (1 / 3)) a b c)

namespace Orbit
'''+perm('turn',flip)+perm('cycle',cyc)+perm('rotate',[2,0,1])+'''noncomputable def halfTurn : Action where
  σ := turn
  rot := Equiv.refl _
  s := fun i => if i = 0 then 1 else -1
  sign := by intro k; split <;> norm_num

noncomputable def thirdTurn : Action where
  σ := cycle
  rot := rotate
  s := fun _ => 1
  sign := by simp

theorem turn_ref : halfTurn.Preserves (rp dat) := by
  have h : ∀ i : Fin 16, ∀ k : Fin 3,
      gp dat (turn i) k = if k = 0 then gp dat i k else (gp dat i k).swap := by decide +kernel
  intro i k
  change rp dat (turn i) k = (if k = 0 then 1 else -1) * rp dat i k
  unfold rp Pz zr
  rw [h]
  split
  · ring
  · simp only [Prod.fst_swap, Prod.snd_swap]; ring

theorem cycle_ref : thirdTurn.Preserves (rp dat) := by
  have h : ∀ i : Fin 16, ∀ k : Fin 3, gp dat (cycle i) k = gp dat i (rotate k) := by decide +kernel
  intro i k
  change rp dat (cycle i) k = 1 * rp dat i (rotate k)
  unfold rp Pz
  rw [h, one_mul]

theorem orbit_eq {Z : Rows} (h : NearP (rp dat) (toN Z)) (hm : Minimum (toE Z)) :
    Z = shape (Z 2 0) (Z 5 0) (Z 5 1) (Z 5 2) := by
  have ht (i : Fin 16) (k : Fin 3) : Z (turn i) k = (if k = 0 then 1 else -1) * Z i k :=
    halfTurn.inherited quadratic constants turn_ref h hm i k
  have hc (i : Fin 16) (k : Fin 3) : Z (cycle i) k = Z i (rotate k) := by
    have := thirdTurn.inherited quadratic constants cycle_ref h hm i k
    exact this.trans (one_mul _)
  have e2 : Z 2 = ![Z 2 0, Z 2 0, Z 2 0] := by
    funext k
    fin_cases k
    · rfl
    · exact hc 2 1
    · exact (hc 2 0).symm
  have e5 : Z 5 = ![Z 5 0, Z 5 1, Z 5 2] := by funext k; fin_cases k <;> rfl
'''
queue=deque([2,5]);seen={2,5}
while queue:
 i=queue.popleft()
 for name,p in [('ht',flip),('hc',cyc)]:
  j=p[i]
  if j in seen:continue
  seen.add(j);queue.append(j)
  row=arr([('-'if q.startswith('-')else '')+{'d':'Z 2 0','a':'Z 5 0','b':'Z 5 1','c':'Z 5 2'}[q[-1]]for q in labels[j]])
  s+=f'  have e{j} : Z {j} = {row} := by\n    funext k\n'
  if name=='ht':s+=f'    change Z (turn {i}) k = _\n    rw [ht, e{i}]\n    fin_cases k <;> norm_num <;> rfl\n'
  else:s+=f'    change Z (cycle {i}) k = _\n    rw [hc, e{i}]\n    fin_cases k <;> rfl\n'
s+='''  funext i
  fin_cases i
'''+''.join(f'  · exact e{i}\n'for i in range(16))+'''
theorem close {Z : Rows} (h : NearP (rp dat) (toN Z)) (i : Fin 16) (k : Fin 3) :
    |Z i k - rp dat i k| ≤ 5 / 10 ^ 6 := by
  have hc := h.close i i.isLt
  have hk := sq_le_dot_self (fun l => toN Z i l - rp dat i l) k.isLt
  simp only [toN_apply] at hk
  exact abs_le_of_sq_le_sq (le_trans (hk.trans hc) (by norm_num)) (by norm_num)

theorem identify {Z : Rows} (h : NearP (rp dat) (toN Z)) (hm : Minimum (toE Z)) :
    toE Z = tetra (Z 5 0) (Z 5 1) (Z 5 2) := by
  have hz : OnSphere Z := (onSphere_iff_dot Z).mpr h.sph
  have e := orbit_eq h hm
  have base : Z 2 = ![Z 2 0, Z 2 0, Z 2 0] := congrFun e 2
  have norm := hz 2
  rw [Fin.sum_univ_three, base] at norm
  change Z 2 0 ^ 2 + Z 2 0 ^ 2 + Z 2 0 ^ 2 = 1 at norm
  have near := (abs_le.mp (close h 2 0)).1
  change -(5 / 10 ^ 6 : ℝ) ≤ Z 2 0 - rp dat 2 0 at near
'''
p=round(reference()[2][0]*2**60)
s+=f'''  have value : gp dat 2 0 = ({p},0) := by decide +kernel
  have pos : (1:ℝ) / 2 < rp dat 2 0 := by
    unfold rp Pz
    rw [value, zr_pair]
    norm_num
  have root : Z 2 0 = Real.sqrt (1/3) := by
    have hn : 0 < Z 2 0 := by linarith
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1 / 3 by norm_num), Real.sqrt_nonneg (1/3 : ℝ)]
  rw [root] at e
  exact congrArg toE e
end Orbit
end N16
'''
(ROOT/'LeanCode/N16/Analytic/Orbit.lean').write_text(s)
if __name__=='__main__':print(labels,flip,cyc)
