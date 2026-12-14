module
public import N16.Crossing.Budget

/-!
# From a numerical inequality on each triple type to the global estimate

The three arguments are the products on the pairs ij, ik and jk. The
centres in the last three terms occur in order i, k, j.
-/
@[expose] public section
namespace N16.Crossing
open N16.Triples N16.Estimates.Crossing Finset CAP.ThreePoint CAP.Wsos
set_option maxHeartbeats 1500000
noncomputable section

def contribution (a : Bool) (e f : Edge) (u v t : ℝ) :=
  (radial a e).term (radial a f) (coord e u) (coord f v) u v t +
  (radial a f).term (radial a e) (coord f v) (coord e u) v u t -
  2*scaled (basis a) (number e) (number f) (coord e u) (coord f v) u v t

def compatible (h : Shape) (u v t : ℝ) : Prop :=
  let (_,_,_,e,f,g) := h
  (zone e).Contains u ∧ (zone f).Contains v ∧ (zone g).Contains t ∧ 0 ≤ det u v t

def balance (h : Shape) (c : Kind) (u v t : ℝ) :=
  let (a,b,d,e,f,g) := h
  amount e c u + amount f c v + amount g c t +
  contribution a e f u v t + contribution d f g v t u + contribution b g e t u v - due c

def Checked (c : Kind) : Prop :=
  ∀ u v t, compatible (template c) u v t → 0 ≤ balance (template c) c u v t

def netForce (x : Family) := corrected x (forceWeight x) (roots x)

theorem netForce_symm (x : Family) (i j k : I) :
    netForce x i k j = netForce x i j k := by
  unfold netForce corrected
  rw [add_comm]
  congr 1
  unfold roots rootedSum
  rw [argument_symm x j k]
  exact if_congr and_comm (scaled_symm _ _ _ _ _ _ _ _) rfl

theorem contribution_le {x : Family} (hx : Minimum x) (h : Marked x)
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) :
    contribution (marked i) (edge i j) (edge i k)
      (argument x i j) (argument x i k) (argument x j k) ≤ -2 * netForce x i j k := by
  obtain ⟨_,hr⟩ := radial_valid (marked i) (edge i j)
  obtain ⟨_,hs⟩ := radial_valid (marked i) (edge i k)
  have a := term_le hx.1 hr hs (fun eq => (error_ne _ _ eq).elim)
    (in_zone hx h ij) (in_zone hx h ik)
  have b := term_le hx.1 hs hr (fun eq => (error_ne _ _ eq).elim)
    (in_zone hx h ik) (in_zone hx h ij)
  rw [argument_symm x j k] at b
  unfold contribution netForce corrected
  simp only [force,if_pos (And.intro ij ik),if_pos (And.intro ik ij),roots,rootedSum,forceWeight,coord]
  simp only [argument,real_inner_comm (x j) (x k)] at a b ⊢
  linarith only [a,b]

def Sufficient (x : Family) (i j k : I) : Prop :=
  target i j k ≤ share x i j k + share x i k j + share x j k i -
    2*(netForce x i j k + netForce x j i k + netForce x k i j)

theorem ordered_sufficient {x : Family} (hx : Minimum x) (h : Marked x)
    (boxes : ∀ c, Checked c) (i j k : I) (hn : Distinct3 i j k) (horder : Ordered i j k) :
    Sufficient x i j k := by
  obtain ⟨ij,ik,jk⟩ := hn
  have hh : compatible (shape i j k) (argument x i j) (argument x i k) (argument x j k) :=
    ⟨in_zone hx h ij,in_zone hx h ik,in_zone hx h jk,det_nonneg hx.1 i j k⟩
  have e := boxes (kind i j k) (argument x i j) (argument x i k) (argument x j k)
  rw [← horder] at e
  specialize e hh
  have hi := contribution_le hx h ij ik
  have hk := contribution_le hx h ik.symm jk.symm
  have hj := contribution_le hx h jk ij.symm
  rw [edge_symm i k,edge_symm j k,argument_symm x i k,argument_symm x j k] at hk
  rw [edge_symm i j,argument_symm x i j,argument_symm x i k,netForce_symm x j i k] at hj
  unfold Sufficient target share
  rw [kind_cycle j i k,kind_symm i j k,kind_cycle i j k]
  simp only [balance,shape] at e
  linarith only [e,hi,hk,hj]

theorem unrotate (x : Family) (i j k : I) (h : Sufficient x j k i) :
    Sufficient x i j k := by
  unfold Sufficient target at h ⊢
  rw [kind_cycle i j k,share_symm x i j k,share_symm x i k j,
    netForce_symm x j i k,netForce_symm x k i j] at h
  linarith only [h]

theorem sufficient {x : Family} (hx : Minimum x) (h : Marked x) (boxes : ∀ c, Checked c)
    (i j k : I) (hn : Distinct3 i j k) : Sufficient x i j k := by
  rcases exists_order i j k hn with a|b|c
  · exact ordered_sufficient hx h boxes _ _ _ hn a
  · exact unrotate x _ _ _ (ordered_sufficient hx h boxes _ _ _ ((distinct3_231 i j k).mpr hn) b)
  · exact unrotate x _ _ _ (unrotate x _ _ _
      (ordered_sufficient hx h boxes _ _ _ ((distinct3_312 i j k).mpr hn) c))

theorem excludes (boxes : ∀ c, Checked c) {x : Family} (hx : Minimum x) :
    ¬ Graph.Realizes x Graph.clique4 := by
  intro h
  obtain ⟨y,hy,hm⟩ := mark hx h
  have q := estimate hy (forceWeight y) (zonal y) (extra y) (roots y) (share y) target
    (zonal_psd hy) (extra_nonpos hm) (roots_psd hy) (roots_zero y)
    (pair_payment hy hm) (sufficient hy hm boxes)
  exact (budget hy).not_ge (q.trans hy.sublevel)

end
end N16.Crossing
