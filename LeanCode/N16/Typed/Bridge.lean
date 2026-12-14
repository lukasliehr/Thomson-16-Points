module
public import N11.ParallelResearch1.Circ.Cell
public import N16.Cover.Sound

/-! # Typed certificates on the actual intervals

Adapted from the Circ cell proof. An all-singleton labelling uses only
the unit norms and injectivity. This matters because the candidate cell
has some upper endpoints larger than 73/100.
-/
@[expose] public section
namespace N11.Circ
open Finset CAP CAP.Wsos
section Source

variable {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)} {p : ℕ → Fin N}

theorem inSource_of_valid {q : ℕ} {C : Cert} {Dm : Dom} (h : onesOk N q C Dm = true) (hx : (∀ i, ‖x i‖ = 1) ∧ Function.Injective x) (hp : InjOn' p N)
    (hin : InCell N Dm.iv x p) : InSource2 q C Dm (clsOf p N) x := by
  obtain ⟨hq, h1, h0, hcuts⟩ := onesOk_sound h
  have hN0 : C.n N = 0 := h0 N le_rfl hq
  have L := labelling_of hp hq h1 (by rw [hN0, Nat.zero_add]) (fun c hc hc' => h0 c hc.le hc')
  have hlt := clsOf_lt_all L hq hN0
  refine ⟨L, hx.1, hx.2, ?_, ?_⟩
  · intro i j hij hle
    have ei := clsOf_lt (hlt i)
    have ej := clsOf_lt (hlt j)
    have hne : clsOf p N i ≠ clsOf p N j := fun e => hij (by rw [← ei, ← ej, e])
    have hl : clsOf p N i < clsOf p N j := lt_of_le_of_ne hle hne
    have := hin _ _ hl (hlt j)
    rw [ei, ej] at this
    exact this
  · intro i j l _ _ _ g' hg'
    rw [hcuts] at hg'
    simp [findCuts] at hg'

end Source

section Conf

variable {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)} {p : ℕ → Fin N}

/-- **The penalized energy on the cell of a certificate.** With the polynomials `pen = (cn / cd) (t - τ)²`, the
energy minus `(cn / cd) ∑ (t_ij - τ_ij)²` exceeds `tp / tq`; the centre `τ_ij` is that of the numbers of the two
points. -/
theorem conf_of_valid {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq cn cd tb T : ℕ}
    {l : List (List Sign2)} (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hmin : Minorant2 P C Dm sP (signOfRows l)) (hb : boundOk2 P C xs sP M tp tq = true)
    (hones : onesOk N P.q C Dm = true) (hpens : pensAre N cn cd tb T sP l = true) (hx : (∀ i, ‖x i‖ = 1) ∧ Function.Injective x) (hp : InjOn' p N)
    (hin : InCell N Dm.iv x p) :
    (tp : ℝ) / tq < energy x - (cn : ℝ) / cd * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (inner ℝ (x i) (x j)
        - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
  have hS := inSource_of_valid hones hx hp hin
  have h := energy2_gt_fin H hdom hmin hb hS
  obtain ⟨hq, h1, h0, hcuts⟩ := onesOk_sound hones
  have hN0 : C.n N = 0 := h0 N le_rfl hq
  have hlt := clsOf_lt_all hS.lab hq hN0
  have e : ∀ i j : Fin N, i < j →
      potV sP (signOfRows l) (clsOf p N i) (clsOf p N j) (inner ℝ (x i) (x j))
        = 1 / ‖x i - x j‖ - (cn : ℝ) / cd * (inner ℝ (x i) (x j)
          - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
    intro i j hij
    have ei := clsOf_lt (hlt i)
    have ej := clsOf_lt (hlt j)
    have hne : clsOf p N i ≠ clsOf p N j := fun e => (ne_of_lt hij) (by rw [← ei, ← ej, e])
    have hmm : min (clsOf p N i) (clsOf p N j) < max (clsOf p N i) (clsOf p N j) := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le]
        exact h'
      · rw [min_eq_right h'.le, max_eq_left h'.le]
        exact h'
    have hmax : max (clsOf p N i) (clsOf p N j) < N := max_lt (hlt i) (hlt j)
    have hpen := (allN_iff _ _).mp ((allN_iff _ _).mp hpens _ hmax) _ hmm
    unfold potV
    rw [penIs_val hpen, one_div_dist (hx.1 i) (hx.1 j)]
    rfl
  have hsum : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        potV sP (signOfRows l) (clsOf p N i) (clsOf p N j) (inner ℝ (x i) (x j))
      = energy x - (cn : ℝ) / cd * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        (inner ℝ (x i) (x j)
          - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
    unfold energy
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    exact e i j (mem_filter.mp hj).2
  rw [hsum] at h
  exact h

end Conf

end N11.Circ

namespace N16.Typed
open Cover N11.Circ CAP CAP.Wsos

def coordinate (p n d v : Nat) : Bool :=
  Nat.blt 0 d && Nat.beq (Nat.add (Nat.mul p 10000) (Nat.mul d 10000))
    (Nat.add (Nat.mul v d) (Nat.mul n 10000))

noncomputable def exactBox (W : Cover.Box) (dm : Dom) : Bool :=
  every (fun j => every (fun i =>
    let t := dm.iv i j
    coordinate t.lp t.ln t.ld (low W i j) &&
    coordinate t.hp t.hn t.hd (high W i j)) j) 16

theorem coordinate_eq (p n d v : ℕ) (h : coordinate p n d v = true) :
    ((p:ℝ)-n)/d = Cover.decode v := by
  unfold coordinate at h
  rw [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr h.1
  have e : (p:ℝ)*10000 + d*10000 = v*d + n*10000 := by
    exact_mod_cast (show p*10000 + d*10000 = v*d + n*10000 from h.2)
  rw [Cover.decode,div_eq_div_iff pos.ne' (by norm_num)]
  linarith

def order (i : ℕ) : Fin 16 := ⟨i%16,Nat.mod_lt _ (by decide)⟩

theorem order_val {a : ℕ} (h : a < 16) : (order a).val = a := Nat.mod_eq_of_lt h

theorem numbering : InjOn' order 16 := by
  intro i j hi hj e
  have he := congrArg Fin.val e
  rwa [order_val hi,order_val hj] at he

theorem class_order (i : Fin 16) : clsOf order 16 i = i.val := by
  have h := clsOf_chosen numbering i.isLt
  rwa [show order i.val = i from Fin.ext (order_val i.isLt)] at h

theorem exactBox_sound {W : Cover.Box} {dm : Dom} (h : exactBox W dm = true)
    {x : Fin 16 → EuclideanSpace ℝ (Fin 3)} (hx : InBox W x) : InCell 16 dm.iv x order := by
  intro i j ij hj
  have hi := ij.trans hj
  have t := (every_iff _ _).mp ((every_iff _ _).mp h _ hj) _ ij
  rw [Bool.and_eq_true] at t
  have lt : order i < order j := Fin.lt_def.mpr (by rw [order_val hi,order_val hj]; exact ij)
  have he := hx (order i) (order j) lt
  rw [order_val hi,order_val hj] at he
  unfold Ival.lo Ival.hi
  rw [coordinate_eq _ _ _ _ t.1,coordinate_eq _ _ _ _ t.2]
  exact he
end N16.Typed
