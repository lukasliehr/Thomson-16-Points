module
public import N16.Triples.Stationary
public import N16.Graph.Counts

/-! # Exact multiplicities in the three-point count certificates -/
@[expose] public section
namespace N16.Triples
open Finset Graph CAP.ThreePoint CAP.Wsos
set_option maxHeartbeats 1500000

noncomputable def flag (A : Adj) (i j : I) : ℝ := if A i j then 1 else 0
noncomputable def incident (A : Adj) (i j k : I) : ℝ := flag A i j * flag A i k
noncomputable def triangle (A : Adj) (i j k : I) : ℝ :=
  if A i j && A i k && A j k then 1 else 0

theorem flag_degree (A : Adj) (i : I) : ∑ j, flag A i j = (deg A i : ℝ) := by
  unfold flag deg adjacent
  rw [← sum_filter]
  simp

theorem total_flag (A : Adj) : ∑ i, ∑ j, flag A i j = (degreeSum A : ℝ) := by
  simp only [flag_degree,degreeSum,Nat.cast_sum]

theorem off_flag (A : Adj) (hd : ∀ i, A i i = false) : off (flag A) = (degreeSum A : ℝ) := by
  rw [←total_flag]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e,flag,hd]
  · rw [if_pos e]

theorem total_triangles (A : Adj) (hd : ∀ i, A i i = false) :
    dsum3 (triangle A) = (orderedTriangles A : ℝ) := by
  unfold dsum3 sum3 orderedTriangles
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases t : Distinct3 i j k
  · simp [t,triangle]
  · rw [if_neg t]
    simp only [Distinct3,not_and,ne_eq] at t
    by_cases a : i = j
    · simp [a,hd]
    by_cases b : i = k
    · simp [b,hd]
    have c := not_not.mp (t a b)
    simp [c,hd]

theorem total_pairs (F : Pair) : dsum3 (fun i j _ => F i j) = 14 * off F := by
  unfold dsum3 sum3 off
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · simp [ij,Distinct3]
  · have eq : (univ.filter (fun k : I => Distinct3 i j k)) = Separation.others i j := by
      ext k
      rw [Finset.mem_filter,and_iff_right (Finset.mem_univ k),Distinct3,Separation.others_iff]
      exact ⟨fun ⟨_,u,v⟩ => ⟨v.symm,u.symm⟩, fun ⟨u,v⟩ => ⟨ij,v.symm,u.symm⟩⟩
    rw [←sum_filter,eq,sum_const,Separation.card_others ij, if_pos ij]
    norm_num

theorem total_constant (c : ℝ) : dsum3 (fun _ _ _ : I => c) = 3360*c := by
  rw [total_pairs (fun _ _ => c)]
  have he (i : I) : (∑ j : I, if i ≠ j then c else 0) = 15*c := by
    have e : (univ.filter (fun j : I => i ≠ j)) = univ.erase i := by ext; simp [ne_comm]
    rw [←sum_filter,e,sum_const,card_erase_of_mem (mem_univ i)]
    norm_num
  unfold off
  simp only [he, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  <;> ring

def Degrees (A : Adj) : Prop := ∀ i, 4 ≤ deg A i ∧ deg A i ≤ 6

theorem total_incident (A : Adj) (hd : ∀ i, A i i = false) (hb : Degrees A) :
    dsum3 (incident A) = 10*(degreeSum A : ℝ) - 480 + 2*(degreeFour A : ℝ) := by
  have eq := sum3_split (incident A)
  have prune : ∀ i j, incident A i j j = flag A i j := by
    intro i j
    simp [incident,flag]
  have zero (i j : I) : incident A i i j = 0 ∧ incident A i j i = 0 := by
    simp [incident,flag,hd]
  have summ : sum3 (incident A) = ∑ i, (deg A i : ℝ)^2 := by
    unfold sum3 incident
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_sum, ← sum_mul, flag_degree,sq]
  have eq' : (∑ i, (deg A i : ℝ)^2) = dsum3 (incident A) + (degreeSum A : ℝ) := by
    rw [summ] at eq
    rw [←off_flag A hd]
    simpa only [prune,(fun i j => (zero i j).1),(fun i j => (zero i j).2),ite_self,
      sum_const_zero,add_zero,off,dsum3,
      show ∀ i, flag A i i = 0 from fun i => by simp [flag,hd]] using eq
  have row (i : I) : (deg A i : ℝ)^2 = 11 * (deg A i : ℝ) - 30 + 2 * (if deg A i = 4 then 1 else 0) := by
    obtain ⟨hl,hu⟩ := hb i
    interval_cases v : deg A i <;> norm_num
  have hf : (∑ i, if deg A i = 4 then (1:ℝ) else 0) = degreeFour A := by
    rw [←sum_filter]
    simp [degreeFour]
  simp only [row,sum_add_distrib,sum_sub_distrib,←mul_sum,hf,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at eq'
  rw [show (∑ i, (deg A i : ℝ)) = degreeSum A by simp [degreeSum]] at eq'
  norm_num at eq'
  linarith

noncomputable def allThree (f : Triple) (i j k : I) := f i j k + f j k i + f k i j
theorem total_allThree (f : Triple) : dsum3 (allThree f) = 3*dsum3 f := by
  unfold allThree
  rw [dsum3_add,dsum3_add,dsum3_231 f,dsum3_312 f]
  ring

/-- Each triangle is counted six times, each edge occurs in fourteen
triples, and the number of incident unordered edge pairs equals
10m − 240 + n₄ when degrees are in the range from 4 to 6. -/
noncomputable def test (A : Adj) (c a b g d : ℝ) (i j k : I) : ℝ :=
  (c-d/560) + (-a/14) * allThree (fun i j _ => flag A i j) i j k +
    (-b) * triangle A i j k + (-g) * allThree (incident A) i j k

theorem total_test (A : Adj) (hd : ∀ i, A i i = false) (hb : Degrees A) (c a b g d : ℝ) :
    dsum3 (test A c a b g d) / 6 = 560*c - a*(degreeSum A : ℝ)/2 - b*(orderedTriangles A : ℝ)/6 -
      g*(5*(degreeSum A : ℝ)-240+(degreeFour A : ℝ)) - d := by
  unfold test
  rw [dsum3_add,dsum3_add,dsum3_add,dsum3_smul,dsum3_smul,dsum3_smul,
    total_constant,total_allThree,total_allThree,total_pairs,off_flag A hd,
    total_incident A hd hb,total_triangles A hd]
  ring

end N16.Triples
