module
public import N16.Graph.Sectors.Contact
public import N16.Graph.TriangleBudget

/-! # Exact multiplicities and the two-triangles-per-edge bound -/

@[expose] public section

namespace N16.Graph.Sectors
open Finset

variable {A : Adj}

theorem even_degree (s : Simple A) : 2 ∣ degreeSum A := by
  rw [← dart_count,twice_edges s]
  exact dvd_mul_left _ _

def link (A : Adj) (i : V) : Adj := fun j k => A i j && A i k && A j k

theorem simple_link (s : Simple A) (i : V) : Simple (link A i) := by
  constructor
  · intro j
    simp [link,s.diag]
  · intro j k
    simp only [link,s.sym j k,Bool.and_comm (A i j) (A i k)]

theorem even_incident (s : Simple A) (i : V) : 2 ∣ incident A i := by
  have eq : incident A i = degreeSum (link A i) := by
    unfold incident degreeSum
    refine sum_congr rfl fun j _ => ?_
    rw [deg,adjacent,Finset.card_filter]
    exact sum_congr rfl fun _ _ => rfl
  rw [eq]
  exact even_degree (simple_link s i)

def firstTri (A : Adj) (i j k : V) : ℕ :=
  if link A i j k ∧ i < j ∧ i < k then 1 else 0

theorem rotateTri (s : Simple A) (i j k : Fin 16) :
    (if A i j && A i k && A j k then (1:ℕ) else 0) =
      firstTri A i j k + firstTri A j k i + firstTri A k i j := by
  have hj : link A j k i = link A i j k := by
    simp only [link,s.sym j i,s.sym k i]
    ac_rfl
  have hk : link A k i j = link A i j k := by
    simp only [link,s.sym k i,s.sym k j]
    ac_rfl
  change (if link A i j k then (1:ℕ) else 0) = _
  unfold firstTri
  rw [hj,hk]
  by_cases h : link A i j k = true
  · have ne (a b : V) (hab : A a b = true) : a ≠ b := by
      rintro rfl; rw [s.diag] at hab; contradiction
    simp only [h,if_true,true_and]
    simp only [link,Bool.and_eq_true] at h
    have aux : ∀ i j k : Fin 16, i ≠ j → i ≠ k → j ≠ k →
        (1 : ℕ) = (if i < j ∧ i < k then 1 else 0) +
          (if j < k ∧ j < i then 1 else 0) + (if k < i ∧ k < j then 1 else 0) := by
      intro i j k ij ik jk
      split_ifs <;> omega
    exact aux i j k (ne _ _ h.1.1) (ne _ _ h.1.2) (ne _ _ h.2)
  · simp [h]

theorem sum_rotate (f : V → V → V → ℕ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem six_triangles (s : Simple A) : 6 ∣ orderedTriangles A := by
  have h₂ : 2 ∣ orderedTriangles A := dvd_sum fun i _ => even_incident s i
  have h₃ : orderedTriangles A = 3 * ∑ i, ∑ j, ∑ k, firstTri A i j k := by
    unfold orderedTriangles
    simp only [rotateTri s,sum_add_distrib]
    rw [sum_rotate (firstTri A),sum_rotate (fun a b c => firstTri A b c a),sum_rotate (firstTri A)]
    ring
  omega

variable {X : Family}

/-- Two contacts have at most two common neighbors. -/
theorem common_limit (hu : ∀ i, ‖X i‖ = 1) (ht : SharpCap X) (hq : ¬ Realizes X clique4)
    {i j : V} (he : contacts X i j = true) :
    (adjacent (contacts X) i ∩ adjacent (contacts X) j).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  simp only [adjacent,mem_inter,mem_filter,mem_univ,true_and] at ha hb hc
  have lens (w : V) (hw : contacts X i w = true ∧ contacts X j w = true) :
      InLens (X i) (X j) (X w) :=
    ⟨hu _,(contacts_iff.mp hw.1).2,ht _ _ (contacts_iff.mp hw.1).1,
      (contacts_iff.mp hw.2).2,ht _ _ (contacts_iff.mp hw.2).1⟩
  have test := three_common (hu _) (hu _) (contacts_iff.mp he).2 (ht _ _ (contacts_iff.mp he).1)
    (lens a ha) (lens b hb) (lens c hc)
  rcases test with h|h|h
  · exact hq (four_contacts he (contacts_iff.mpr ⟨hab,h.le⟩) ha.1 hb.1 ha.2 hb.2)
  · exact hq (four_contacts he (contacts_iff.mpr ⟨hac,h.le⟩) ha.1 hc.1 ha.2 hc.2)
  · exact hq (four_contacts he (contacts_iff.mpr ⟨hbc,h.le⟩) hb.1 hc.1 hb.2 hc.2)

def pages (A : Adj) (i j : V) := (adjacent A i ∩ adjacent A j).card

theorem incident_pages (A : Adj) (i : V) : incident A i = ∑ j ∈ adjacent A i, pages A i j := by
  rw [incident_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  have eq : ((adjacent A i).filter fun k => A j k = true) = adjacent A i ∩ adjacent A j := by
    ext k
    simp [adjacent]
  simp [eq,pages]

theorem full_pages (A : Adj) (i : V) :
    (∑ _j ∈ adjacent A i, (2:ℕ)) = 2 * deg A i := by simp [deg,mul_comm]

def loss (A : Adj) (i : V) := 2*deg A i - incident A i

theorem page_budget (s : Simple A) (h : ∀ i j, A i j = true → pages A i j ≤ 2) :
    orderedTriangles A ≤ 2 * degreeSum A ∧ 2 * degreeSum A ≠ orderedTriangles A + 2 := by
  have low (i : V) : incident A i ≤ 2*deg A i := by
    rw [incident_pages,← full_pages]
    exact sum_le_sum fun j hj => h i j (mem_filter.mp hj).2
  have total : (∑ i, loss A i) + orderedTriangles A = 2 * degreeSum A := by
    change (∑ i, loss A i) + (∑ i, incident A i) = 2 * ∑ i, deg A i
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (low i)
  have short (i j : V) (e : A i j = true) (hn : pages A i j < 2) : 2 ≤ loss A i := by
    have lt : incident A i < 2*deg A i := by
      rw [incident_pages,← full_pages]
      exact sum_lt_sum (fun k hk => h i k (mem_filter.mp hk).2)
        ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩,hn⟩
    have := even_incident s i
    unfold loss
    omega
  refine ⟨by omega,?_⟩
  intro eq
  have find : ∃ i j, A i j = true ∧ pages A i j < 2 := by
    by_contra! bad
    have full : 2 * degreeSum A ≤ orderedTriangles A := by
      change 2 * (∑ i,deg A i) ≤ ∑ i,incident A i
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [incident_pages,← full_pages]
      exact sum_le_sum fun j hj => bad i j (mem_filter.mp hj).2
    omega
  obtain ⟨i,j,e,hn⟩ := find
  have ne : i ≠ j := by rintro rfl; rw [s.diag] at e; exact Bool.false_ne_true e
  have h₁ := short i j e hn
  have h₂ := short j i ((s.sym j i).trans e) (by rw [pages,inter_comm]; exact hn)
  have pair : (∑ l ∈ ({i,j} : Finset V), loss A l) ≤ ∑ l, loss A l :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair ne] at pair
  omega

#print axioms six_triangles
#print axioms page_budget
end N16.Graph.Sectors
