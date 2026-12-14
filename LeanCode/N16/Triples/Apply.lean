module
public import N16.Triples.PairBudget
/-! # From four triple types to one affine estimate on a minimizer -/
@[expose] public section
namespace N16.Triples.Statistics
open Finset Graph CAP.ThreePoint CAP.Wsos
open scoped RealInnerProductSpace
set_option maxHeartbeats 2500000
noncomputable section

def label (x : Family) (i j : I) := (contacts x i j).toNat
def coordinate (x : Family) (t : Bool) (i j : I) :=
  (zone t (label x i j)).norm (argument x i j)

theorem label_rev (x : Family) (i j : I) : label x j i = label x i j := by
  unfold label
  rw [(Sectors.simple_contacts x).sym j i]

theorem rev (x : Family) (t : Bool) (i j : I) :
    coordinate x t j i = coordinate x t i j := by
  rw [coordinate,coordinate,label_rev,argument,argument,real_inner_comm]

theorem within {x : Family} (hx : Minimum x) (t : Bool) (i j : I) (ne : i ≠ j) :
    (zone t (label x i j)).Contains (argument x i j) := by
  have cap := hx.cap i j ne
  unfold label argument
  cases h : contacts x i j
  · have bot := N11.Circ.inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
    have hi : ⟪x i,x j⟫ ≤ 3/10 :=
      le_of_not_ge fun a => Bool.false_ne_true (h.symm.trans (contacts_iff.mpr ⟨ne,a⟩))
    norm_num [zone,Zone.Contains,Zone.point,Zone.center,Zone.mid,Zone.rad]
    constructor <;> linarith
  · have lo := (contacts_iff.mp h).2
    cases t <;> norm_num [zone,Zone.Contains,Zone.point,Zone.center,Zone.mid,Zone.rad] <;>
      constructor <;> linarith

def forceWeight (s : Statistics) (t : Bool) (x : Family) (i j : I) :=
  (s.radial (label x i j)).st (coordinate x t i j)

def S (s : Statistics) (t : Bool) (x : Family) (i j k : I) : ℝ :=
  block x s.modes (label x i) (coordinate x t i) i j k

def Zval (s : Statistics) (x : Family) (i j : I) :=
  Legendre.kernel s.Z 0 0 (argument x i j) / 2^96

def transfer (s : Statistics) (t : Bool) (x : Family) (i j k : I) :=
  s.payment (page (contacts x) i j k) (label x i j) (coordinate x t i j) (argument x i j)

structure Approved (s : Statistics) (tight : Bool) : Prop where
  shapes : s.Checked tight
  positive : Legendre.ok s.Z 1 = true
  empty : s.shared 0 = []
  radial0 : (s.radial 0).Valid (s.radial 0) .far
  radial1 : (s.radial 1).Valid (s.radial 1) (cond tight .tight .edge)
  safe : ∀ a b : Bool, (s.radial b.toNat).error = 0 → (s.radial a.toNat).limit = 0

variable {s : Statistics} {t : Bool} {x : Family}

theorem Approved.radial (h : s.Approved t) (b : Bool) :
    (s.radial b.toNat).Valid (s.radial b.toNat) (zone t b.toNat) := by
  cases b
  · exact h.radial0
  · cases t <;> exact h.radial1

theorem pair_proof (h : s.Approved t) (hx : Minimum x) (hd : Degrees (contacts x))
    (hq : ¬ Realizes x clique4) (i j : I) (ij : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then s.transfer t x i j k else 0)
      + s.S t x i j j + s.S t x j i i + 2*s.Zval x i j ≤ charge x (s.forceWeight t x) i j := by
  have hm := s.pay_sum h.empty hx hd hq i j ij (coordinate x t i j) (argument x i j)
  rw [←sum_filter,show univ.filter (fun k : I => i ≠ k ∧ j ≠ k) = Separation.others i j by
    ext k
    rw [Finset.mem_filter,and_iff_right (mem_univ k),Separation.others_iff]
    exact ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩⟩]
  have low := (h.radial (contacts x i j) _ _ (within hx t i j ij) (norm_nonneg _)
    (Separation.chord_sq (hx.1.1 i) (hx.1.1 j))).1
  have le : s.h (label x i j) (coordinate x t i j) ≤ charge x (s.forceWeight t x) i j := by
    unfold charge forceWeight
    rw [label_rev x i j,rev x t i j]
    exact low
  unfold S block
  simp only [if_pos (And.intro ij ij),if_pos (And.intro ij.symm ij.symm),
    label_rev x i j,rev x t i j,real_inner_self_eq_norm_sq,hx.1.1,one_pow,real_inner_comm (x i) (x j)]
  unfold transfer label Zval argument
  unfold fixed argument at hm
  unfold label at le
  linarith only [hm,le]

theorem compare_root (h : s.Approved t) (hx : Minimum x) (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) :
    s.k (label x i j) (label x i k) (coordinate x t i j) (coordinate x t i k)
      (argument x i j) (argument x i k) (argument x j k)
      ≤ -2 * corrected x (s.forceWeight t x) (s.S t x) i j k := by
  have q (a b : I) (ha : i ≠ a) (hb : i ≠ b) :
      (s.radial (label x i a)).term (s.radial (label x i b))
        (coordinate x t i a) (coordinate x t i b)
        (argument x i a) (argument x i b) (argument x a b) ≤ force x (s.forceWeight t x) i a b := by
    rw [force,if_pos ⟨ha,hb⟩]
    exact term_le hx.1 (h.radial _) (h.radial _) (h.safe _ _) (within hx t _ _ ha) (within hx t _ _ hb)
  have a := q j k ij ik
  have b := q k j ik ij
  rw [show argument x k j = argument x j k from real_inner_comm _ _] at b
  unfold Statistics.k rootVal corrected S block
  rw [if_pos ⟨ij,ik⟩]
  unfold argument at a b ⊢
  linarith only [a,b]

end
end N16.Triples.Statistics
