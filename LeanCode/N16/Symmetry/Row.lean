module
public import N16.Symmetry.Labels
/-!
# Recognizing the four tetrahedron vertices

The fifth row (counting from zero) contains no copy of −1/3.
Its entries at each of the four tetrahedral labels occur exactly once.
These facts can be checked at much coarser resolution than the energy.
-/
@[expose] public section
noncomputable section
namespace N16.Symmetry
open Precision
set_option maxHeartbeats 1500000
set_option maxRecDepth 200000

def rounded : Fin 16 → ℕ :=
  ![1775386063078197652165594550689659663124182717773383356619977,
    1165053565951300708666281300371624050478974511424489658869186,
    421544654856908019872034179288541841419201784352787684972975,
    527456221394109495055035413279966542379113321899302854412936,
    1859509700380062886079435887913517360548616552204531664472886,
    0,
    391864612428861788197517955368111810023583385582403360643550,
    1444997701106758002861880555329241411220548676316861575125869,
    391864612428861788197517955368111810023583385582403360643550,
    343101262818306500796506507829375255492248316275399231375450,
    998084120513079500274320188931022728276893426676245405361395,
    1165053565951300708666281300371624050478974511424489658869186,
    1444997701106758002861880555329241411220548676316861575125869,
    1881512674103495847037898941480965081383568965951217412004573,
    1191489423368919598993494519517974255653068341543377796141203,
    998084120513079500274320188931022728276893426676245405361395]

theorem row_ok : ∀ i : Fin 16, test i (rounded i) = true := by decide +kernel

theorem avoids : ∀ i, 3 * rounded i + 10^56 < 4 * 10^60 ∨
    4 * 10^60 + 10^56 < 3 * rounded i := by decide +kernel

theorem distinct : ∀ i j, anchor i → i ≠ j →
    rounded i + 10^56 < rounded j ∨ rounded j + 10^56 < rounded i := by
  decide +kernel

theorem no_partner {X : Family} (hp : Precise X) (j : Fin 16) :
    inner ℝ (X 5) (X j) ≠ -(1/3) := by
  intro he
  have a := hp.read j _ (row_ok j)
  rw [abs_le,he] at a
  rcases avoids j with h|h
  · have e : 3 * (rounded j:ℝ) + 10^56 < 4 * 10^60 := by exact_mod_cast h
    linarith
  · have e : 4 * (10:ℝ)^60 + 10^56 < 3 * (rounded j:ℝ) := by exact_mod_cast h
    linarith

theorem separates {X : Family} (hp : Precise X) {i j : Fin 16} (hi : anchor i)
    (he : inner ℝ (X 5) (X i) = inner ℝ (X 5) (X j)) : i = j := by
  by_contra hn
  have a := hp.read i _ (row_ok i)
  have b := hp.read j _ (row_ok j)
  rw [abs_le] at a b
  rcases distinct i j hi hn with h|h
  · have e : (rounded i:ℝ) + 10^56 < rounded j := by exact_mod_cast h
    linarith
  · have e : (rounded j:ℝ) + 10^56 < rounded i := by exact_mod_cast h
    linarith

end N16.Symmetry
