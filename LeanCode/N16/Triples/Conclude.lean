module
public import N16.Triples.Apply
public import N16.Separation.Degree3

/-! # The affine inequality of a verified three-point estimate -/
@[expose] public section
namespace N16
open Finset Graph CAP.ThreePoint CAP.Wsos
open scoped RealInnerProductSpace
set_option maxHeartbeats 2500000
noncomputable section

theorem Minimum.degrees {x : Family} (hx : Minimum x) (v : Fin 16) :
    4 ≤ degree x v ∧ degree x v ≤ 6 := by
  have ha := hx.degree_range v
  have hb := hx.not_three v
  omega

namespace Triples.Statistics

variable {s : Statistics} {t : Bool} {x : Family}

def chargeTest (s : Statistics) (x : Family) :=
  test (contacts x) (unit s.C) (unit s.A) (unit s.B) (unit s.G) (unit s.D)

theorem due_eq (s : Statistics) (x : Family) (i j k : I) :
    s.chargeTest x i j k = s.due (page (contacts x) i j k) := by
  have sym := (Sectors.simple_contacts x).sym
  simp only [chargeTest,test,allThree,incident,flag,triangle,due,page]
  rw [sym k i,sym j i,sym k j]
  rcases Bool.eq_false_or_eq_true (contacts x i j) with a|a <;>
    rcases Bool.eq_false_or_eq_true (contacts x i k) with b|b <;>
    rcases Bool.eq_false_or_eq_true (contacts x j k) with c|c <;>
    norm_num [a,b,c,N11.Circ.pairs, show Nat.div 6 2 = 3 by decide, show Nat.div 2 2 = 1 by decide, show Nat.div 0 2 = 0 by decide] <;> ring

private theorem turn (x : Family) (i j : I) : argument x j i = argument x i j :=
  real_inner_comm _ _

theorem triangle_proof (h : s.Approved t) (hx : Minimum x) (i j k : I)
    (hd : Distinct3 i j k) :
    s.chargeTest x i j k ≤
      s.transfer t x i j k + s.transfer t x i k j + s.transfer t x j k i -
        2*(corrected x (s.forceWeight t x) (s.S t x) i j k +
           corrected x (s.forceWeight t x) (s.S t x) j i k +
           corrected x (s.forceWeight t x) (s.S t x) k i j) := by
  obtain ⟨ij,ik,jk⟩ := hd
  have a := compare_root h hx i j k ij ik
  have b := compare_root h hx j i k ij.symm jk
  have c := compare_root h hx k i j ik.symm jk.symm
  rw [label_rev x i j,rev x t i j,turn x i j] at b
  rw [label_rev x i k,rev x t i k,turn x i k,label_rev x j k,rev x t j k,turn x j k] at c
  have l := h.shapes.line (contacts x i j) (contacts x i k) (contacts x j k) _ _ _
    (within hx t i j ij) (within hx t i k ik) (within hx t j k jk) (det_nonneg hx.1 i j k)
  change 0 ≤ s.balance (page (contacts x) i j k)
    (label x i j) (label x i k) (label x j k) (coordinate x t i j) (coordinate x t i k)
    (coordinate x t j k) (argument x i j) (argument x i k) (argument x j k) at l
  have pe : page (contacts x) i k j = page (contacts x) i j k := by
    unfold page
    rw [(Sectors.simple_contacts x).sym k j,add_comm (contacts x i k).toNat]
  have pf : page (contacts x) j k i = page (contacts x) i j k := by
    unfold page
    rw [(Sectors.simple_contacts x).sym j i,(Sectors.simple_contacts x).sym k i]
    omega
  rw [due_eq,transfer,transfer,transfer,pe,pf]
  unfold balance Statistics.k at l
  unfold Statistics.k at a b c
  rw [rootVal_symm s.modes (s.radial (label x j k)) (s.radial (label x i j))] at l
  linarith only [a,b,c,l]

def gain (s : Statistics) : ℝ :=
  560*unit s.C - 16*(Legendre.kernel s.Z 0 0 1 / 2^96)

theorem affine (h : s.Approved t) (hx : Minimum x) (hq : ¬ Realizes x clique4) :
    s.gain - unit s.A * ((degreeSum (contacts x):ℝ)/2) -
      unit s.B * ((orderedTriangles (contacts x):ℝ)/6) -
      unit s.G * ((degreeFour (contacts x):ℝ)+10*((degreeSum (contacts x):ℝ)/2)-240) -
      unit s.D ≤ U₀ := by
  have deg : Degrees (contacts x) := fun i => by rw [deg_eq]; exact hx.degrees i
  have hz : 0 ≤ ∑ i, ∑ j, s.Zval x i j := by
    unfold Zval
    simp only [←sum_div]
    exact div_nonneg (Legendre.psd h.positive x hx.1.1 (fun _ => 0) (fun _ => by decide))
      (by positivity)
  have he := estimate hx (s.forceWeight t x) (s.Zval x) (fun _ _ => 0) (s.S t x)
    (s.transfer t x) (s.chargeTest x) hz (by simp [off])
    (fun i => block_psd hx.1.1 s.modes _ _ i) (by intro i j; simp [S,block])
    (by intro i j ij; rw [add_zero]; exact pair_proof h hx deg hq _ _ ij)
    (triangle_proof h hx)
  have ed : (∑ i, s.Zval x i i) = 16*(Legendre.kernel s.Z 0 0 1 / 2^96) := by
    simp [Zval,argument,real_inner_self_eq_norm_sq,hx.1.1,I]
  rw [chargeTest,total_test _ (Sectors.simple_contacts x).diag deg,ed] at he
  unfold gain
  linarith only [he,hx.sublevel]

end Triples.Statistics
end
end N16
