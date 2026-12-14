module
public import N16.Graph.Sectors.Quadrant

/-!
# Lifting quadrant parity to a triangular sector in three dimensions

The coordinates (a,b,c) correspond to the pole and the two ends of a
fixed edge. Over the closed projected quadrant the open segment has
constant sign in its first coordinate, or lies wholly in the base plane.
-/

@[expose] public section
noncomputable section

namespace N16.Graph.Sectors
open Classical

structure Coord where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Coord

def next (x y : Coord) : Prop := NextPos x.a y.a ∧ NextPos x.b y.b ∧ NextPos x.c y.c

def hits (x y : Coord) : Prop :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p*x.b + q*y.b = 0 ∧
    0 < p*x.c + q*y.c ∧ 0 < p*x.a + q*y.a

def flip (x : Coord) : Coord := ⟨x.a,x.c,x.b⟩

def window (x y : Coord) (p q : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ 0 ≤ p*x.b + q*y.b ∧ 0 ≤ p*x.c + q*y.c

def clear (x y : Coord) : Prop := ∀ p q, window x y p q →
  p*x.a + q*y.a = 0 → x.a = 0 ∧ y.a = 0

def guard (x y : Coord) : Prop :=
  ∃ p q, window x y p q ∧ 0 < p*x.a + q*y.a

variable {x y : Coord}

theorem clear_swap (h : clear x y) : clear y x := by
  intro p q hw ha
  have hw' : window x y q p := ⟨hw.2.1,hw.1,by rw [add_comm]; exact hw.2.2.1,
    by rw [add_comm]; exact hw.2.2.2⟩
  exact (h q p hw' (by rw [add_comm]; exact ha)).symm

theorem clear_flip (h : clear x y) : clear x.flip y.flip :=
  fun p q hw => h p q ⟨hw.1,hw.2.1,hw.2.2.2,hw.2.2.1⟩

theorem guard_swap {x y : Coord} : guard y x ↔ guard x y := by
  have aux {x y : Coord} : guard x y → guard y x := by
    rintro ⟨p,q,hw,ha⟩
    exact ⟨q,p,⟨hw.2.1,hw.1,by rw [add_comm]; exact hw.2.2.1,
      by rw [add_comm]; exact hw.2.2.2⟩,by rw [add_comm]; exact ha⟩
  exact ⟨aux,aux⟩

theorem guard_flip {x y : Coord} : guard x.flip y.flip ↔ guard x y := by
  have aux {x y : Coord} : guard x y → guard x.flip y.flip := by
    rintro ⟨p,q,hw,ha⟩
    exact ⟨p,q,⟨hw.1,hw.2.1,hw.2.2.2,hw.2.2.1⟩,ha⟩
  exact ⟨aux (x := x.flip) (y := y.flip),aux⟩

theorem positive (h : clear x y) (g : guard x y) {p q : ℝ}
    (hw : window x y p q) : 0 < p*x.a + q*y.a := by
  by_contra! hle
  obtain ⟨s,t,hs,hh⟩ := g
  let L := -(p*x.a + q*y.a)
  let M := s*x.a + t*y.a
  have hl : 0 ≤ L := neg_nonneg.mpr hle
  have hm : 0 < M := hh
  have combine (a b : ℝ) (h₁ : 0 ≤ s*a + t*b) (h₂ : 0 ≤ p*a + q*b) :
      0 ≤ (L*s+M*p)*a + (L*t+M*q)*b := by
    linarith only [mul_nonneg hl h₁,mul_nonneg hm.le h₂]
  have hw' : window x y (L*s+M*p) (L*t+M*q) :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg hl hs.1.le) (mul_pos hm hw.1),
     add_pos_of_nonneg_of_pos (mul_nonneg hl hs.2.1.le) (mul_pos hm hw.2.1),
     combine _ _ hs.2.2.1 hw.2.2.1,combine _ _ hs.2.2.2 hw.2.2.2⟩
  obtain ⟨hx,hy⟩ := h _ _ hw' (by unfold L M; ring)
  simp [hx,hy] at hh

theorem hit_iff (h : clear x y) : hits x y ↔ guard x y ∧ axis x.b x.c y.b y.c := by
  constructor
  · rintro ⟨p,q,hp,hq,hb,hc,ha⟩
    exact ⟨⟨p,q,⟨hp,hq,hb.ge,hc.le⟩,ha⟩,p,q,hp,hq,hb,hc⟩
  · rintro ⟨g,p,q,hp,hq,hb,hc⟩
    exact ⟨p,q,hp,hq,hb,hc,positive h g ⟨hp,hq,hb.ge,hc.le⟩⟩

private theorem scale {a b : ℝ} (h : NextPos a b) :
    ∃ n : ℝ, ∀ m : ℝ, n ≤ m → 0 < m*a + b := by
  rcases h with ha|⟨ha,hb⟩
  · refine ⟨(-b)/a + 1,?_⟩
    intro m hm
    have := (div_lt_iff₀ ha).mp (show -b/a < m by linarith)
    linarith
  · exact ⟨0,fun _ _ => by simpa [ha]⟩

private theorem next_of_scale {a b n : ℝ} (h : ∀ m : ℝ, n ≤ m → 0 < m*a + b) :
    NextPos a b := by
  rcases lt_trichotomy 0 a with ha|ha|ha
  · exact Or.inl ha
  · exact Or.inr ⟨ha.symm,by simpa [← ha] using h n le_rfl⟩
  · obtain ⟨k,hk⟩ := scale (a := -a) (b := -b) (Or.inl (neg_pos.mpr ha))
    linarith only [h _ (le_max_left n k),hk _ (le_max_right n k)]

theorem next_iff (h : clear x y) : next x y ↔
    guard x y ∧ NextPos x.b y.b ∧ NextPos x.c y.c := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨i,hi⟩ := scale ha
    obtain ⟨j,hj⟩ := scale hb
    obtain ⟨k,hk⟩ := scale hc
    let m := max (max i j) (max k 1)
    have h₁ : max i j ≤ m := le_max_left _ _
    have h₂ : max k 1 ≤ m := le_max_right _ _
    exact ⟨⟨m,1,⟨lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans h₂),zero_lt_one,
      by rw [one_mul]; exact (hj _ ((le_max_right _ _).trans h₁)).le,
      by rw [one_mul]; exact (hk _ ((le_max_left _ _).trans h₂)).le⟩,
      by rw [one_mul]; exact hi _ ((le_max_left _ _).trans h₁)⟩,hb,hc⟩
  · rintro ⟨g,hb,hc⟩
    obtain ⟨j,hj⟩ := scale hb
    obtain ⟨k,hk⟩ := scale hc
    refine ⟨next_of_scale (n := max (max j k) 1) ?_,hb,hc⟩
    intro m hm
    have h₁ := (le_max_left _ _).trans hm
    have hw : window x y m 1 := ⟨lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hm),
      zero_lt_one, by rw [one_mul]; exact (hj _ ((le_max_left _ _).trans h₁)).le,
      by rw [one_mul]; exact (hk _ ((le_max_right _ _).trans h₁)).le⟩
    simpa using positive h g hw

theorem segment (h : clear x y) (ne : x.b*y.c-x.c*y.b ≠ 0) :
    flag (hits x y) + flag (hits x.flip y.flip) = flag (next x y) + flag (next y x) := by
  rw [hit_iff h,hit_iff (clear_flip h),next_iff h,next_iff (clear_swap h),guard_flip,
    guard_swap (x := x) (y := y)]
  by_cases hg : guard x y
  · simp only [hg,true_and]
    exact axes _ _ _ _ ne
  · simp [hg]

#print axioms segment
end Coord
end N16.Graph.Sectors

