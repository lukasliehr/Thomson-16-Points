module

public import N16.Separation.LayerSound

/-!
# Assembly of a checked pair witness
-/

@[expose] public section

namespace N16.Separation

open Finset CAP.UniPos

def unpack (w : CAP.UniPos.Params) (hp : ℕ) :=
  (List.range (2*w.D+1)).map fun i => ((coefZ w hp i).toNat, (-(coefZ w hp i)).toNat)

private theorem monomials (f : ℕ → ℤ) (n : ℕ) (t : ℝ) :
    (∑ i ∈ range n, (f i : ℝ)*t^i) =
      univariate t ((List.range n).map fun i => ((f i).toNat, (-(f i)).toNat)) := by
  induction n generalizing f with
  | zero => simp [univariate]
  | succ n ih =>
    have d : ((f 0).toNat : ℝ) - ((-(f 0)).toNat : ℝ) = (f 0 : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (f 0)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, univariate, d, sum_range_succ']
    have e := ih (fun i => f (i+1))
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [← e]
    simp [pow_succ, mul_assoc, mul_comm, add_comm, Function.comp_def, mul_sum]

theorem poly_bound {d : PairData} (hd : 0 < d.D)
    {w : CAP.UniPos.Params} {hp : ℕ} {l : List ℕ}
    (hu : unpack w hp = d.h) (hok : CAP.UniPos.check w hp d.D l = true)
    (t : ℝ) (hl : -1 ≤ t) (ht : t < 1) : d.H t ≤ 1 / Real.sqrt (2-2*t) := by
  have he : hEval w hp t = univariate t d.h := by
    rw [hEval,monomials,← hu]
    rfl
  have h := check_sound _ _ _ _ hok t hl ht
  rw [PairData.H,div_le_iff₀ (by positivity : 0 < (d.D:ℝ)), one_div, mul_comm, ← div_eq_mul_inv, ← he]
  exact h

/-- Only certificate-side premises. Each is supplied by a kernel check. -/
structure Checked (d : PairData) (x y : Window) (s : Span) (ls : List Slice)
    (w : CAP.UniPos.Params) (hp : ℕ) (l : List ℕ) : Prop where
  den : 0 < d.D
  scale : 0 < s.scale
  shift : -1/2 ≤ signed d.force / K
  diagonal : d.H 1 = (d.h1:ℝ)/d.D
  connect : unpack w hp = d.h
  lower : CAP.UniPos.check w hp d.D l = true
  square : (difference d.h d.h0 (d.modes.map Mode.feat)).check = true
  relate : Fast.agrees 1024 23 d s ls = true
  cover : ls.all (Fast.positive x y) = true
  nonempty : ls ≠ []

theorem Checked.positive {d : PairData} {x y : Window} {s : Span} {ls : List Slice}
    {w : CAP.UniPos.Params} {hp : ℕ} {l : List ℕ} (h : Checked d x y s ls w hp l)
    {r q t : ℝ} (hx : x.covers r) (hy : y.covers q) (ht : s.contains t) :
    0 < (Expr.residual d).value r q t := by
  have hrows : ls.all Fast.shape = true := by
    refine List.all_eq_true.mpr fun p hp => ?_
    have a := List.all_eq_true.mp h.cover p hp
    rw [Fast.positive,Bool.and_eq_true] at a
    exact a.1
  have htree : ls.all (Fast.ok x y) = true := by
    exact List.all_eq_true.mpr fun p hp => Fast.positive_ok _ _ _ (List.all_eq_true.mp h.cover p hp)
  exact residual_pos h.scale (Fast.agrees_identity hrows h.relate) htree h.nonempty hx hy ht

theorem Checked.contradiction {d : PairData} {X Y : Window} {s : Span} {ls : List Slice}
    {w : CAP.UniPos.Params} {hp : ℕ} {l : List ℕ} (h : Checked d X Y s ls w hp l)
    {x : Family} (hu : ∀ k, ‖x k‖ = 1) (hi : Function.Injective x) (bal : Balanced x)
    {i j : Fin 16} (hne : i ≠ j) (hE : N16.energy x ≤ 92911655303 / 10^9)
    (htl : -1 < inner ℝ (x i) (x j)) (ht : s.contains (inner ℝ (x i) (x j)))
    (hs : ∀ k ∈ others i j, X.covers ‖x i-x k‖ ∧ Y.covers ‖x j-x k‖) : False := by
  refine pair_impossible d h.den h.shift (poly_bound h.den h.connect h.lower)
    h.diagonal h.square hu hi bal hne hE htl ?_
  exact fun k hk => h.positive (hs k hk).1 (hs k hk).2 ht

end N16.Separation
