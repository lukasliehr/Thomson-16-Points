module

public import N16.Separation.Identity

/-!
# From the checked identity to positivity on the unit sphere
-/

@[expose] public section

namespace N16.Separation

open N11.Circ

noncomputable def univariate (t : ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | s :: l => ((s.1 : ℝ) - s.2) + t * univariate t l

theorem horner_value (x y z : ℝ) (arg : Expr) (cs : List (ℕ × ℕ)) :
    (Expr.horner arg cs).value x y z = univariate (arg.value x y z) cs := by
  induction cs with
  | nil => simp [Expr.horner, Expr.value, univariate]
  | cons c cs ih =>
    cases cs with
    | nil => simp [Expr.horner, Expr.coeff, Expr.value, univariate]
    | cons b bs =>
      rw [Expr.horner, Expr.value, Expr.value, ih, univariate]
      rfl

theorem circle_value (x y z : ℝ) (n : ℕ) :
    ((Expr.circle n).1.value x y z, (Expr.circle n).2.value x y z) =
      circ (z - x * y) ((1 - x ^ 2) * (1 - y ^ 2)) n := by
  induction n with
  | zero => simp [circ, Expr.circle, Expr.A, Expr.value]
  | succ n ih =>
    rw [circ, ← ih]
    simp only [Expr.circle, Expr.value, Expr.A, Expr.W, Nat.cast_ofNat, Nat.cast_one, pow_two]

noncomputable def Feature.term (D : ℕ) (g : Feature) : LTerm :=
  ⟨g.weight, D, fun x => univariate x g.radial, g.order⟩

theorem form_value (x y z : ℝ) (D : ℕ) (g : Feature) :
    g.form.value x y z / D = (g.term D).val x y z := by
  have hc := congrArg Prod.fst (circle_value x y z g.order)
  change (Expr.circle g.order).1.value x y z = _ at hc
  simp only [Feature.form, Expr.value, horner_value, hc, Feature.term, LTerm.val]
  ring

theorem expansion_value (x y z : ℝ) (D : ℕ) (gs : List Feature) :
    (expansion gs).value x y z / D =
      ((gs.map (Feature.term D)).map fun τ => τ.val x y z).sum := by
  induction gs with
  | nil => simp [expansion, Expr.value]
  | cons g gs ih =>
    rw [expansion, Expr.value, add_div, ih, form_value]
    simp only [List.map_cons, List.sum_cons]

/-- Every checked expansion gives a positive semidefinite kernel on the sphere.
The constant contribution is removed before the double sum. -/
theorem expansion_psd {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, ‖x i‖ = 1) (D : ℕ) {cs : List (ℕ × ℕ)} {c : ℕ} {gs : List Feature}
    (h : (difference cs c gs).check = true) :
    0 ≤ ∑ i, ∑ j, (univariate (inner ℝ (x i) (x j)) cs / D - (c : ℝ) / D) := by
  refine lp_psd hx (fun t => univariate t cs / D) ((c : ℝ) / D)
    (gs.map (Feature.term D)) ?_
  intro u v t
  have ht := Expr.check_sound h u v t
  rw [difference, Expr.value, Expr.value, horner_value, Expr.value, Expr.value] at ht
  rw [← expansion_value, ← sub_div, sub_eq_zero.mp ht]

end N16.Separation
