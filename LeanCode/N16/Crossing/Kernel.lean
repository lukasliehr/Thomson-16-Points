module
public import N16.Crossing.Ordering
public import N16.Triples.Star
public import N16.Triples.Radial.Crossing
public import Certificates.Estimates.Crossing.Formula

/-!
# The two bundles of circular modes

The polynomial features in each bundle were formed with a factor
2000^(10-k) on each side. The denominator of each rank-one term
removes both factors. Its sign is always positive.
-/
@[expose] public section
namespace N16.Crossing
open N16.Triples N16.Estimates.Crossing Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

def scaled (M : Basis) (a b : ℕ) (u v r s w : ℝ) :=
  (M.map fun m => phi m a u * phi m b v * harmonic m.k r s w / scale m.k).sum

theorem scaled_symm (M : Basis) (a b : ℕ) (u v r s w : ℝ) :
    scaled M a b u v r s w = scaled M b a v u s r w := by
  unfold scaled
  congr 1
  refine List.map_congr_left fun m _ => ?_
  unfold harmonic
  rw [mul_comm (phi _ _ _),mul_comm r s,mul_comm (1-r^2)]

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale;positivity

theorem value_val (M : Basis) (x y z : ℝ) (a b : Arg) (w : Fr) :
    (value M a b w).val x y z =
      scaled M a.label b.label (a.arg.value x y z) (b.arg.value x y z)
        (a.dot.val x y z) (b.dot.val x y z) (w.val x y z) := by
  simp only [value,Fr.val_total,List.map_map,Function.comp_def,Fr.val_div _ _ _ _ (scale_pos _),
    mode_val,scaled]

def rootedSum (x : Family) (M : Basis) (lab : I → ℕ) (p : I → ℝ) (i j k : I) :=
  if i ≠ j ∧ i ≠ k then
    scaled M (lab j) (lab k) (p j) (p k) (argument x i j) (argument x i k) (argument x j k)
  else 0

theorem rootedSum_psd {x : Family} (hu : ∀ i, ‖x i‖ = 1)
    (M : Basis) (lab : I → ℕ) (p : I → ℝ) (i : I) :
    0 ≤ ∑ j, ∑ k, rootedSum x M lab p i j k := by
  induction M with
  | nil => simp [rootedSum,scaled]
  | cons m M ih =>
    let v := fun j => if i ≠ j then phi m (lab j) (p j) else 0
    have e (j k : I) :
        rootedSum x (m::M) lab p i j k =
          v j * v k * harmonic m.k ⟪x i,x j⟫ ⟪x i,x k⟫ ⟪x j,x k⟫ / scale m.k +
            rootedSum x M lab p i j k := by
      by_cases a : i = j <;> by_cases b : i = k <;>
        simp only [v,rootedSum,scaled,List.map_cons,List.sum_cons,a,b,Ne,not_true_eq_false,
          and_true,false_and,and_false,if_true,if_false,not_false_eq_true,
          mul_zero,zero_mul,zero_div,zero_add,argument]
    simp only [e,sum_add_distrib,←sum_div]
    exact add_nonneg (div_nonneg (harmonic_psd x hu i m.k v) (Nat.cast_nonneg _)) ih

def basis (b : Bool) := cond b bundleA bundleB

def zone : Edge → Zone
  | .side | .diagonal => .edge
  | .mixed | .outside => .free

def number : Edge → ℕ
  | .side => 0
  | .diagonal => 1
  | .mixed => 2
  | .outside => 3

def radial : Bool → Edge → Radial
  | _,.side => rSA
  | _,.diagonal => rDA
  | true,.mixed => rXA
  | false,.mixed => rXB
  | _,.outside => rYB

theorem radial_valid (b : Bool) (e : Edge) : ∃ s, (radial b e).Valid s (zone e) := by
  cases e with
  | side => exact ⟨_,validSA⟩
  | diagonal => exact ⟨_,validDA⟩
  | mixed => cases b; exact ⟨_,validXB⟩; exact ⟨_,validXA⟩
  | outside => exact ⟨_,validYB⟩

theorem error_ne (b : Bool) (e : Edge) : (radial b e).error ≠ 0 := by
  cases e <;> cases b <;> decide +kernel

theorem in_zone {x : Family} (hx : Minimum x) (h : Marked x)
    {i j : I} (ne : i ≠ j) : (zone (edge i j)).Contains (argument x i j) := by
  have low := N11.Circ.inner_ge_neg_one (hx.1.1 i) (hx.1.1 j)
  have high := hx.cap i j ne
  have hh : Zone.free.Contains (argument x i j) := by
    norm_num [Zone.Contains,Zone.point,Zone.center,Zone.mid,Zone.rad,argument]
    constructor <;> linarith
  by_cases a : marked i = true <;> by_cases b : marked j = true
  · have hh' : Zone.edge.Contains (argument x i j) := by
      norm_num [Zone.Contains,Zone.point,Zone.center,Zone.mid,Zone.rad,argument]
      exact ⟨(h.rel i j a b ne).1, by linarith⟩
    simp only [edge,a,b]

    split <;> exact hh'
  · simp [edge,a,Bool.eq_false_iff.mpr b,zone,hh]
  · simp [edge,Bool.eq_false_iff.mpr a,b,zone,hh]
  · simp [edge,Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b,zone,hh]

def coord (e : Edge) (r : ℝ) := (zone e).norm r

def roots (x : Family) (i j k : I) :=
  rootedSum x (basis (marked i)) (fun h => number (edge i h))
    (fun h => coord (edge i h) (argument x i h)) i j k

def forceWeight (x : Family) (i j : I) :=
  (radial (marked i) (edge i j)).st (coord (edge i j) (argument x i j))

def zonal (x : Family) (i j : I) :=
  Legendre.kernel z (color i) (color j) (argument x i j) / 2^96

theorem roots_psd {x : Family} (hx : Minimum x) (i : I) :
    0 ≤ ∑ j, ∑ k, roots x i j k := rootedSum_psd hx.1.1 _ _ _ i

theorem roots_zero (x : Family) (i j : I) :
    roots x i i j = 0 ∧ roots x i j i = 0 := by simp [roots,rootedSum]

theorem zonal_psd {x : Family} (hx : Minimum x) : 0 ≤ ∑ i, ∑ j, zonal x i j := by
  simp only [zonal,←sum_div]
  exact div_nonneg (Legendre.psd z_ok x hx.1.1 color color_lt) (by positivity)

end
end N16.Crossing
