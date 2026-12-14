module
public import N16.Precision.Gram
/-! # Four reference inner products with the vertices of the tetrahedron -/
@[expose] public section
noncomputable section
namespace N16.Precision
open Finset Analytic Local LData N11.Circ

set_option maxHeartbeats 1500000
set_option maxRecDepth 200000

def sample (p q : Pt) (s : ℕ) : Bool :=
  let d := p.d * q.d
  let l := (10^60) * wPos p q
  let r := (10^60) * wNeg p q + s * d
  Nat.blt 0 d && Nat.ble l (r+d) && Nat.ble r (l+d)

theorem sample_bound {p q : Pt} {s : ℕ} (h : sample p q s = true) :
    |inner ℝ p.vec q.vec - (1 - (s:ℝ) / 10^60)| ≤ 1 / 10^60 := by
  simp only [sample,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have hd : (0 : ℝ) < p.d * (q.d : ℝ) := by exact_mod_cast h.1.1
  have hm := one_sub_inner (p := p) (q := q)
    (Nat.pos_of_mul_pos_right h.1.1) (Nat.pos_of_mul_pos_left h.1.1)
  rw [eq_div_iff hd.ne'] at hm
  have hl : (10:ℝ)^60 * (wPos p q:ℝ) ≤
      10^60 * (wNeg p q:ℝ) + (s:ℝ)*(p.d*(q.d:ℝ)) + p.d*(q.d:ℝ) := by exact_mod_cast h.1.2
  have hr : (10:ℝ)^60 * (wNeg p q:ℝ) + (s:ℝ)*(p.d*(q.d:ℝ)) ≤
      10^60 * (wPos p q:ℝ) + p.d*(q.d:ℝ) := by exact_mod_cast h.2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hm,hl,hr]

def test (j s : ℕ) : Bool := sample (data.point 5) (data.point j) s

theorem Precise.read {x : Family} (h : Precise x) (j : I) (s : ℕ)
    (ht : test j s = true) :
    |inner ℝ (x 5) (x j) - (1 - (s:ℝ)/10^60)| ≤ 41/10^58 := by
  have e : |inner ℝ (Upper.competitor 5) (Upper.competitor j) - (1 - (s:ℝ)/10^60)|
      ≤ 1/10^60 :=
    sample_bound (p := data.point 5) (q := data.point j) ht
  have a := h 5 j
  rw [abs_le] at a e ⊢
  constructor <;> linarith

def a₀ : ℝ := 0.9101919405218037578587366882032669187116964727686073997
def b₀ : ℝ := 0.3351223186552951353836586469864454887616801520353919960
def c₀ : ℝ := -0.2434002114794727874150371533325664391107198784059922310

def close (a b c : ℝ) : Prop :=
  |a - a₀| ≤ 1/10^55 ∧ |b - b₀| ≤ 1/10^55 ∧ |c - c₀| ≤ 1/10^55

private def d : ℝ := Real.sqrt (1/3)

private theorem sb :
    0.577350269189625764509148780501957455647601751270126876018602 ≤ d ∧
    d ≤ 0.577350269189625764509148780501957455647601751270126876018603 := by
  unfold d
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

private theorem close_of_product (u v : ℝ)
    (h : |2*d*u - 2*d*v| ≤ 1/10^55) : |u-v| ≤ 1/10^55 := by
  have hd : 1 ≤ 2*d := by linarith only [sb.1]
  rw [←mul_sub,abs_mul,abs_of_pos (by linarith : 0 < 2*d)] at h
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hd) h

theorem coordinates {a b c : ℝ} (h : Precise (tetra a b c)) : close a b c := by
  have e2 := h.read 2 421544654856908019872034179288541841419201784352787684972975 (by decide +kernel)
  have e3 := h.read 3 527456221394109495055035413279966542379113321899302854412936 (by decide +kernel)
  have e14 := h.read 14 1191489423368919598993494519517974255653068341543377796141203 (by decide +kernel)
  have e4 := h.read 4 1859509700380062886079435887913517360548616552204531664472886 (by decide +kernel)
  simp only [tetra,inner_toE,Fin.sum_univ_three,Nat.cast_ofNat] at e2 e3 e14 e4
  change |(a * d + b * d + c * d) - _| ≤ _ at e2
  change |(a * d + b * -d + c * -d) - _| ≤ _ at e3
  change |(a * -d + b * d + c * -d) - _| ≤ _ at e14
  change |(a * -d + b * -d + c * d) - _| ≤ _ at e4
  rw [abs_le] at e2 e3 e14 e4
  refine ⟨close_of_product a a₀ ?_,close_of_product b b₀ ?_,close_of_product c c₀ ?_⟩
  · rw [abs_le]
    unfold a₀
    constructor <;> linarith only [e2,e3,sb]
  · rw [abs_le]
    unfold b₀
    constructor <;> linarith only [e2,e14,sb]
  · rw [abs_le]
    unfold c₀
    constructor <;> linarith only [e2,e4,sb]

end N16.Precision
