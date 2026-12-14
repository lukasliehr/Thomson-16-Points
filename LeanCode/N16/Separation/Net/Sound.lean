module
public import N16.Separation.Net.Tensor

/-!
# A verified Bernstein tree on the cube

The high half of the packed tensor stores a lower bound for the
negative constraint. On a feasible point this bound is nonpositive.
-/
@[expose] public section
namespace N16.Separation.Net
open CAP Finset

def Good (P : Params) (x : ℕ) : Prop :=
  ∀ u v t : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ t → t ≤ 1 →
    net P x true u v t ≤ 0 → 0 ≤ net P x false u v t

variable {P : Params} {x : ℕ}

private theorem mix {c e : ℝ} {d : ℕ} {a b : ℕ → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : ∀ i ≤ d, 0 ≤ c*a i + e*b i) :
    0 ≤ c * bern d u a + e * bern d u b := by
  unfold bern
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_nonneg fun i hi => ?_
  rw [mul_left_comm c,mul_left_comm e,←mul_add]
  exact mul_nonneg (weight_nonneg hu hu' _ _) (h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))

theorem good_leaf (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true)
    {c e : ℕ} (hg : P.ge x c e = true) : Good P x := by
  intro u v t hu hu' hv hv' ht ht' h
  obtain ⟨hc,he⟩ := Params.leaf_digits hw hf hg
  have b : 0 ≤ (c : ℝ)*net P x false u v t + (e : ℝ)*net P x true u v t := by
    unfold net
    refine mix hu hu' fun i hi => mix hv hv' fun j hj => mix ht ht' fun k hk => ?_
    have f := he _ (index_lt hi hj hk)
    have g : ((c:ℝ)+e)*P.bias ≤
        c*(slot P.w x (index P i j k):ℝ) + e*(slot P.w x (P.count+index P i j k):ℝ) := by
      exact_mod_cast f
    simp only [coeff,cond_false,cond_true,zero_add]
    linarith
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  exact nonneg_of_mul_nonneg_right
    (by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) e) h]) hc'

private theorem exists_half {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 1) :
    ∃ (l : Bool) (x : ℝ), 0 ≤ x ∧ x ≤ 1 ∧ half l x = w := by
  rcases le_total w (1/2) with ht|ht
  · exact ⟨true,2*w,by linarith,by linarith,by simp [half]⟩
  · exact ⟨false,2*w-1,by linarith,by linarith,by simp [half]⟩

theorem good_fork (hw : P.b + 2 ≤ P.w) (hf : P.fits x = true) (a : ℕ)
    (hL : Good P (P.split a true x)) (hR : Good P (P.split a false x)) :
    Good P x := by
  intro u v t hu hu' hv hv' ht ht' h
  have H (l : Bool) : Good P (P.split a l x) := by cases l;exact hR;exact hL
  match a with
  | 0 =>
    obtain ⟨l,s,hs,hs',rfl⟩ := exists_half hu hu'
    exact le_trans (H l s v t hs hs' hv hv' ht ht'
      (le_trans (net_lower hw hf 0 l true hs hs' hv hv' ht ht') h))
      (net_lower hw hf 0 l false hs hs' hv hv' ht ht')
  | 1 =>
    obtain ⟨l,s,hs,hs',rfl⟩ := exists_half hv hv'
    exact le_trans (H l u s t hu hu' hs hs' ht ht'
      (le_trans (net_lower hw hf 1 l true hu hu' hs hs' ht ht') h))
      (net_lower hw hf 1 l false hu hu' hs hs' ht ht')
  | a+2 =>
    obtain ⟨l,s,hs,hs',rfl⟩ := exists_half ht ht'
    exact le_trans (H l u v s hu hu' hv hv' hs hs'
      (le_trans (net_lower hw hf (a+2) l true hu hu' hv hv' hs hs') h))
      (net_lower hw hf (a+2) l false hu hu' hv hv' hs hs')

theorem check_sound (hw : P.b + 2 ≤ P.w) {tree : Tree} (h : check P tree x = true) :
    Good P x := by
  induction tree generalizing x with
  | leaf c e =>
    change (P.fits x && P.ge x c e) = true at h
    rw [Bool.and_eq_true] at h
    exact good_leaf hw h.1 h.2
  | fork a l r hl hr =>
    change (P.fits x && check P l (P.split a true x) && check P r (P.split a false x)) = true at h
    simp only [Bool.and_eq_true] at h
    exact good_fork hw h.1.1 a (hl h.1.2) (hr h.2)

theorem sound {tree : Tree} (h : ok P tree x = true) : Good P x := by
  rw [ok,Bool.and_eq_true,Nat.ble_eq] at h
  exact check_sound h.1 h.2

/-- info: 'N16.Separation.Net.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound
end N16.Separation.Net
