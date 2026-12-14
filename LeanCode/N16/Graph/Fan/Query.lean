module
public import N16.Graph.Fan.Budget
public import N16.Graph.LinkTable.Header
public import N16.Graph.Sectors.Multiplicity
/-!
# Reading a partial link in a packed adjacency matrix

The vertex list enumerates the currently marked neighbors exactly once.
A projected closed bit certifies that no further point of the link can
be adjacent to that neighbor.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP N16.Cover Finset
set_option maxHeartbeats 1500000

noncomputable def gather (s ids : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i r => Nat.add r (cond (tbit s (dig ids i)) (pow i) 0)

noncomputable def induced (R ids : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i g => Nat.add g (Nat.shiftLeft (gather (slot 16 R (dig ids i)) ids i) (pairs i))

theorem gather_eq (s ids d : ℕ) :
    gather s ids d = nbCode (fun i => tbit s (dig ids i) = true) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show gather s ids (d+1) = gather s ids d + cond (tbit s (dig ids d)) (pow d) 0 from rfl,ih]
    rw [nbCode,pow_eq]
    cases tbit s (dig ids d) <;> simp [add_comm]

theorem gather_lt (s ids d : ℕ) : gather s ids d < 2^d := by
  rw [gather_eq]
  exact nbCode_lt _ _

theorem gather_bit (s ids : ℕ) {d i : ℕ} (hi : i < d) :
    tbit (gather s ids d) i = tbit s (dig ids i) := by
  rw [gather_eq]
  exact Bool.eq_iff_iff.mpr (nbCode_bit _ _ _ hi)

theorem induced_succ (R ids d : ℕ) :
    induced R ids (d+1) =
      induced R ids d + gather (slot 16 R (dig ids d)) ids d * 2^pairs d := by
  rw [← Nat.shiftLeft_eq]
  rfl

theorem induced_lt (R ids d : ℕ) : induced R ids d < 2^pairs d := by
  induction d with
  | zero => exact Nat.two_pow_pos _
  | succ d ih =>
    rw [induced_succ,pairs_succ,pow_add,mul_comm (2^pairs d)]
    have e := Nat.mul_le_mul_right (2^pairs d) (gather_lt (slot 16 R (dig ids d)) ids d)
    rw [Nat.succ_mul] at e
    omega

theorem induced_bit (R ids : ℕ) {d i j : ℕ} (hi : i < j) (hj : j < d) :
    adjG (induced R ids d) i j = tbit (slot 16 R (dig ids j)) (dig ids i) := by
  rw [adjG_lt hi]
  induction d with
  | zero => omega
  | succ d ih =>
    rw [induced_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [tbit_ext_lo (induced_lt R ids d) (pairs_add_lt hi h)]
      exact ih h
    · rw [tbit_ext_hi (induced_lt R ids _),gather_bit _ _ hi]

structure Order (s ids d : ℕ) : Prop where
  inj : ∀ i j, i < d → j < d → dig ids i = dig ids j → i=j
  mem : ∀ i < d, tbit s (dig ids i) = true
  complete : ∀ k, tbit s k = true → ∃ j < d, dig ids j = k

theorem Order.lt {s ids d n : ℕ} (h : Order s ids d) (hs : s < 2^n) {i : ℕ} (hi : i < d) :
    dig ids i < n := by
  by_contra! hle
  have t := h.mem _ hi
  rw [tbit_eq_testBit,Nat.testBit_lt_two_pow
    (hs.trans_le (Nat.pow_le_pow_right (by decide) hle))] at t
  contradiction

variable {X : Family} {p : ℕ → Fin 16} {P : Patch} {R w ids d : ℕ}

theorem adjacency (h : Fits X p P) (r : Matrix P R) {i j : ℕ} (hi : i < P.n) (hj : j < P.n) :
    tbit (slot 16 R i) j = contacts X (p i) (p j) := by
  rw [r i j hi hj]
  by_cases ne : i=j
  · subst j
    simp [contacts]
  have np : p i ≠ p j := fun e => ne (h.inj _ _ hi hj e)
  apply Bool.eq_iff_iff.mpr
  rw [contacts_iff,and_iff_right np,show (i != j) = true by simp [ne],Bool.true_and]
  exact h.adj _ _ hi hj ne

theorem partial_link (h : Fits X p P) (r : Matrix P R)
    (hw : w < P.n) (hs : slot 16 R w < 2^P.n) (o : Order (slot 16 R w) ids d) :
    LinkTable.Partial X (p w) d (induced R ids d) (gather P.closed ids d)
      (fun i => p (dig ids i)) := by
  have ht (i : ℕ) (hi : i < d) := o.lt hs hi
  refine ⟨?_,?_,induced_lt _ _ _,gather_lt _ _ _,?_,?_⟩
  · intro i j hi hj e
    exact o.inj _ _ hi hj (h.inj _ _ (ht i hi) (ht j hj) e)
  · intro i hi
    have e := o.mem i hi
    rw [adjacency h r hw (ht i hi)] at e
    exact mem_filter.mpr ⟨mem_univ _,contacts_iff.mp e⟩
  · intro i j ij hj
    rw [induced_bit R ids ij hj,adjacency h r (ht j hj) (ht i (ij.trans hj))]
    exact (Sectors.simple_contacts X).sym _ _
  · intro i hi hc y hy hcy
    rw [gather_bit _ _ hi] at hc
    obtain ⟨j,hj,rfl⟩ := h.closed _ (ht _ hi) hc y (contacts_iff.mp hcy).2
    have e : tbit (slot 16 R w) j = true := by
      rw [adjacency h r hw hj,contacts_iff]
      exact (mem_filter.mp hy).2
    obtain ⟨l,hl,e'⟩ := o.complete _ e
    exact ⟨l,hl,congrArg p e'⟩

theorem next_link {row y} (h : Fits X p P)
    (hw : w < P.n) (hs : slot 16 R w < 2^P.n) (o : Order (slot 16 R w) ids d)
    (hr : LinkTable.Result X (p w) d (fun i => p (dig ids i)) row)
    (fresh : ¬Labelled p P.n y) (ha : tbit (maskOf X p P.n y) w = true) :
    tbit (LinkTable.next row) (gather (maskOf X p P.n y) ids d) = true := by
  have ne {i : ℕ} (hi : i < P.n) : p i ≠ y := fun e => fresh ⟨i,hi,e⟩
  apply hr.attach y (mem_filter.mpr ⟨mem_univ _,ne hw,(maskOf_spec hw).mp ha⟩)
    (fun _ hi => ne (o.lt hs hi)) _ (gather_lt _ _ _)
  intro i hi
  rw [gather_bit _ _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_spec (o.lt hs hi),contacts_iff,and_iff_right (ne (o.lt hs hi))]

end N16.Graph.Fan
