module
public import N16.Graph.Sectors.Frame

/-!
# Disjoint interiors of the minor contact arcs

A positive-ray relation between two disjoint edges forces the other
four pairs to be contacts. A sum of squares proves this directly from
the stationary cap and the contact threshold.
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors
open scoped RealInnerProductSpace
open N11.Circ

def Intersect (u v x y : P) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a • u + b • v = c • x + d • y

theorem Intersect.left {u v x y : P} (h : Intersect u v x y) : Intersect v u x y := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := h
  exact ⟨b,a,c,d,hb,ha,hc,hd,by rw [add_comm,e]⟩

theorem Intersect.right {u v x y : P} (h : Intersect u v x y) : Intersect u v y x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := h
  exact ⟨a,b,d,c,ha,hb,hd,hc,by rw [e,add_comm]⟩

theorem Intersect.symm {u v x y : P} (h : Intersect u v x y) : Intersect x y u v := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := h
  exact ⟨c,d,a,b,hc,hd,ha,hb,e.symm⟩

private theorem gram_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    0 < a^2+b^2+c^2+d^2 + 3/5*(a*b+c*d-a*c) - 717/500*(a*d+b*c+b*d) := by
  linarith only [sq_nonneg ((a+c)-3/5*(b+d)),sq_nonneg (b+d),
    mul_pos (add_pos ha hc) (add_pos hb hd),sq_nonneg (a-c+b-d),
    sq_nonneg (a-c),sq_nonneg (b-d)]

variable {X : Family} {u v x y : V}

theorem contacts_rev (h : contacts X u v = true) : contacts X v u = true := by
  rw [contacts_iff] at h ⊢
  rw [real_inner_comm]
  exact ⟨h.1.symm,h.2⟩

theorem intersect_contact (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X)
    (e : contacts X u v = true) (f : contacts X x y = true)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hi : Intersect (X u) (X v) (X x) (X y)) : contacts X u x = true := by
  refine contacts_iff.mpr ⟨hux,?_⟩
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := hi
  have E : ⟪a • X u + b • X v,a • X u + b • X v⟫ +
      ⟪c • X x + d • X y,c • X x + d • X y⟫ =
      2 * ⟪a • X u + b • X v,c • X x + d • X y⟫ := by rw [eq,two_mul]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at E
  simp only [real_inner_comm (X u) (X v),real_inner_comm (X x) (X y),real_inner_self_eq_norm_sq,hu] at E
  linarith only [E,gram_pos ha hb hc hd,
    mul_le_mul_of_nonneg_left (contacts_iff.mp e).2 (mul_pos ha hb).le,
    mul_le_mul_of_nonneg_left (contacts_iff.mp f).2 (mul_pos hc hd).le,
    mul_le_mul_of_nonneg_left h.le (mul_pos ha hc).le,
    mul_le_mul_of_nonneg_left (ht _ _ huy) (mul_pos ha hd).le,
    mul_le_mul_of_nonneg_left (ht _ _ hvx) (mul_pos hb hc).le,
    mul_le_mul_of_nonneg_left (ht _ _ hvy) (mul_pos hb hd).le]

theorem four_contacts (e : contacts X u v = true) (f : contacts X x y = true)
    (hux : contacts X u x = true) (huy : contacts X u y = true)
    (hvx : contacts X v x = true) (hvy : contacts X v y = true) : Realizes X clique4 := by
  let p : Fin 4 → Fin 16 := ![u,v,x,y]
  have z : ∀ i j : Fin 4, i ≠ j → contacts X (p i) (p j) = true := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact (h rfl).elim | exact e | exact f | exact hux | exact huy | exact hvx | exact hvy |
        exact contacts_rev e | exact contacts_rev f | exact contacts_rev hux |
        exact contacts_rev huy | exact contacts_rev hvx | exact contacts_rev hvy
  have hid : Function.Injective p := fun i j h => by
    by_contra hn
    exact (contacts_iff.mp (z i j hn)).1 h
  have hm : Matches (contacts X) u clique4 := by
    refine ⟨p,hid,fun i hi => congrArg p (show i = (0 : Fin 4) from Fin.ext hi),?_,?_⟩
    · intro i j hn
      rw [z i j hn]
      exact (by decide : ∀ i j : Fin 4, i ≠ j → adjG clique4.edges i j = true) i j hn
    · intro i hi
      exact False.elim ((by decide : ∀ i : Fin 4, tbit clique4.closed i ≠ true) i hi)
  obtain ⟨q,_,h⟩ := matches_iff.mp hm
  exact ⟨q,h⟩

theorem no_disjoint (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (e : contacts X u v = true) (f : contacts X x y = true)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hi : Intersect (X u) (X v) (X x) (X y)) : False :=
  hq (four_contacts e f (intersect_contact hu ht e f hux huy hvx hvy hi)
    (intersect_contact hu ht e (contacts_rev f) huy hux hvy hvx hi.right)
    (intersect_contact hu ht (contacts_rev e) f hvx hvy hux huy hi.left)
    (intersect_contact hu ht (contacts_rev e) (contacts_rev f) hvy hvx huy hux hi.left.right))

theorem in_arc (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X)
    (e : contacts X u v = true) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (eq : c • X x = a • X u + b • X v) : x = u ∨ x = v := by
  by_contra! hn
  have Em : ⟪X x,c • X x⟫ = ⟪X x,a • X u + b • X v⟫ := by rw [eq]
  have En : ⟪c • X x,c • X x⟫ = ⟪a • X u + b • X v,a • X u + b • X v⟫ := by rw [eq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at Em En
  simp only [real_inner_comm (X u) (X v),real_inner_self_eq_norm_sq,hu] at Em En
  have h : c ≤ 717/1000 * (a + b) := by
    linarith only [Em,mul_le_mul_of_nonneg_left (ht _ _ hn.1) ha,
      mul_le_mul_of_nonneg_left (ht _ _ hn.2) hb]
  have low : 13/20 * (a+b)^2 ≤ c^2 := by
    linarith only [En,sq_nonneg (a-b),mul_le_mul_of_nonneg_left (contacts_iff.mp e).2 (mul_nonneg ha hb)]
  linarith only [low,pow_le_pow_left₀ hc.le h 2,pow_pos hc 2]

theorem common_end (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X)
    (e : contacts X u v = true) (f : contacts X u y = true)
    (hi : Intersect (X u) (X v) (X u) (X y)) : v = y := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := hi
  rcases le_total a c with h|h
  · have eq' : b • X v = (c-a) • X u + d • X y := by
      rw [sub_smul,sub_add_eq_add_sub,← eq,add_sub_cancel_left]
    exact (in_arc hu ht f (sub_nonneg.mpr h) hd.le hb eq').resolve_left (contacts_iff.mp e).1.symm
  · have eq' : d • X y = (a-c) • X u + b • X v := by
      rw [sub_smul,sub_add_eq_add_sub,eq,add_sub_cancel_left]
    exact ((in_arc hu ht e (sub_nonneg.mpr h) hb.le hd eq').resolve_left (contacts_iff.mp f).1.symm).symm

theorem meet (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    (e : contacts X u v = true) (f : contacts X x y = true)
    (hi : Intersect (X u) (X v) (X x) (X y)) :
    u = x ∧ v = y ∨ u = y ∧ v = x := by
  by_cases hux : u = x
  · subst x; exact Or.inl ⟨rfl,common_end hu ht e f hi⟩
  by_cases huy : u = y
  · subst y; exact Or.inr ⟨rfl,common_end hu ht e (contacts_rev f) hi.right⟩
  by_cases hvx : v = x
  · subst x; exact Or.inr ⟨common_end hu ht (contacts_rev e) f hi.left,rfl⟩
  by_cases hvy : v = y
  · subst y; exact Or.inl ⟨common_end hu ht (contacts_rev e) (contacts_rev f) hi.left.right,rfl⟩
  exact (no_disjoint hu ht hq e f hux huy hvx hvy hi).elim

theorem ray_avoid (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) {r : P} (hg : Generic X r)
    (e : contacts X u v = true) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (eq : c • X x = a • X u + b • X v) : False := by
  have hn := generic_edge hu ht hg e
  have t : det r (X u) (c • X x) ≠ 0 := by
    rw [eq,det_mix3,det23,mul_zero,zero_add]
    exact mul_ne_zero hb.ne' hn
  have s : det r (X v) (c • X x) ≠ 0 := by
    rw [eq,det_mix3,det23,mul_zero,add_zero,det_swap]
    exact mul_ne_zero ha.ne' (neg_ne_zero.mpr hn)
  have scale (w : P) : det r w (c • X x) = c * det r w (X x) := by
    simpa using det_mix3 (X x) (X x) r w c 0
  rw [scale] at t s
  have h : 0 < c := hc.lt_of_ne (left_ne_zero_of_mul t).symm
  rcases in_arc hu ht e ha.le hb.le h eq with h|h
  · rw [h,det23,mul_zero] at t
    contradiction
  · rw [h,det23,mul_zero] at s
    contradiction

#print axioms meet
end N16.Graph.Sectors
