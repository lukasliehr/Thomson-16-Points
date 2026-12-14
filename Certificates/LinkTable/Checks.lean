module
public import N16.Graph.LinkTable.Accepted
public import Certificates.LinkTable.Rows0
public import Certificates.LinkTable.Rows1
public import Certificates.LinkTable.Rows2
public import Certificates.LinkTable.Rows3
public import Certificates.LinkTable.Rows4
public import Certificates.LinkTable.Rows5

/-! # Exhaustiveness of the six threshold tables -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
@[expose] public section
namespace N16.Graph.LinkTable

theorem covers_0 : ∀ P ∈ links, P ∈ earlier 0 ∨ Accepted t0 0 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inr ⟨by decide +kernel,row_0_0⟩,
    Or.inr ⟨by decide +kernel,row_0_1⟩,
    Or.inr ⟨by decide +kernel,row_0_2⟩,
    Or.inr ⟨by decide +kernel,row_0_3⟩,
    Or.inr ⟨by decide +kernel,row_0_4⟩,
    Or.inr ⟨by decide +kernel,row_0_5⟩,
    Or.inr ⟨by decide +kernel,row_0_6⟩,
    Or.inr ⟨by decide +kernel,row_0_7⟩,
    Or.inr ⟨by decide +kernel,row_0_8⟩,
    Or.inr ⟨by decide +kernel,row_0_9⟩,
    Or.inr ⟨by decide +kernel,row_0_10⟩,
    Or.inr ⟨by decide +kernel,row_0_11⟩,
    Or.inr ⟨by decide +kernel,row_0_12⟩,
    Or.inr ⟨by decide +kernel,row_0_13⟩,
    Or.inr ⟨by decide +kernel,row_0_14⟩,
    by simp⟩

theorem covers_1 : ∀ P ∈ links, P ∈ earlier 1 ∨ Accepted t1 1 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inr ⟨by decide +kernel,row_1_0⟩,
    Or.inr ⟨by decide +kernel,row_1_1⟩,
    Or.inr ⟨by decide +kernel,row_1_2⟩,
    Or.inr ⟨by decide +kernel,row_1_3⟩,
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_1_5⟩,
    Or.inr ⟨by decide +kernel,row_1_6⟩,
    Or.inr ⟨by decide +kernel,row_1_7⟩,
    Or.inr ⟨by decide +kernel,row_1_8⟩,
    Or.inr ⟨by decide +kernel,row_1_9⟩,
    Or.inr ⟨by decide +kernel,row_1_10⟩,
    Or.inr ⟨by decide +kernel,row_1_11⟩,
    Or.inr ⟨by decide +kernel,row_1_12⟩,
    Or.inr ⟨by decide +kernel,row_1_13⟩,
    Or.inr ⟨by decide +kernel,row_1_14⟩,
    by simp⟩

theorem covers_2 : ∀ P ∈ links, P ∈ earlier 2 ∨ Accepted t2 2 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inr ⟨by decide +kernel,row_2_0⟩,
    Or.inr ⟨by decide +kernel,row_2_1⟩,
    Or.inr ⟨by decide +kernel,row_2_2⟩,
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_2_5⟩,
    Or.inr ⟨by decide +kernel,row_2_6⟩,
    Or.inr ⟨by decide +kernel,row_2_7⟩,
    Or.inr ⟨by decide +kernel,row_2_8⟩,
    Or.inr ⟨by decide +kernel,row_2_9⟩,
    Or.inr ⟨by decide +kernel,row_2_10⟩,
    Or.inr ⟨by decide +kernel,row_2_11⟩,
    Or.inr ⟨by decide +kernel,row_2_12⟩,
    Or.inr ⟨by decide +kernel,row_2_13⟩,
    Or.inr ⟨by decide +kernel,row_2_14⟩,
    by simp⟩

theorem covers_3 : ∀ P ∈ links, P ∈ earlier 3 ∨ Accepted t3 3 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inr ⟨by decide +kernel,row_3_0⟩,
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_3_2⟩,
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_3_5⟩,
    Or.inr ⟨by decide +kernel,row_3_6⟩,
    Or.inr ⟨by decide +kernel,row_3_7⟩,
    Or.inr ⟨by decide +kernel,row_3_8⟩,
    Or.inr ⟨by decide +kernel,row_3_9⟩,
    Or.inr ⟨by decide +kernel,row_3_10⟩,
    Or.inr ⟨by decide +kernel,row_3_11⟩,
    Or.inr ⟨by decide +kernel,row_3_12⟩,
    Or.inr ⟨by decide +kernel,row_3_13⟩,
    Or.inr ⟨by decide +kernel,row_3_14⟩,
    by simp⟩

theorem covers_4 : ∀ P ∈ links, P ∈ earlier 4 ∨ Accepted t4 4 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inr ⟨by decide +kernel,row_4_0⟩,
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_4_5⟩,
    Or.inr ⟨by decide +kernel,row_4_6⟩,
    Or.inr ⟨by decide +kernel,row_4_7⟩,
    Or.inr ⟨by decide +kernel,row_4_8⟩,
    Or.inr ⟨by decide +kernel,row_4_9⟩,
    Or.inr ⟨by decide +kernel,row_4_10⟩,
    Or.inr ⟨by decide +kernel,row_4_11⟩,
    Or.inr ⟨by decide +kernel,row_4_12⟩,
    Or.inr ⟨by decide +kernel,row_4_13⟩,
    Or.inr ⟨by decide +kernel,row_4_14⟩,
    by simp⟩

theorem covers_5 : ∀ P ∈ links, P ∈ earlier 5 ∨ Accepted t5 5 P := by
  unfold links
  simp only [List.forall_mem_cons]
  exact ⟨
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inl (by simp [earlier,priority]),
    Or.inr ⟨by decide +kernel,row_5_5⟩,
    Or.inr ⟨by decide +kernel,row_5_6⟩,
    Or.inr ⟨by decide +kernel,row_5_7⟩,
    Or.inr ⟨by decide +kernel,row_5_8⟩,
    Or.inr ⟨by decide +kernel,row_5_9⟩,
    Or.inr ⟨by decide +kernel,row_5_10⟩,
    Or.inr ⟨by decide +kernel,row_5_11⟩,
    Or.inr ⟨by decide +kernel,row_5_12⟩,
    Or.inr ⟨by decide +kernel,row_5_13⟩,
    Or.inr ⟨by decide +kernel,row_5_14⟩,
    by simp⟩

theorem covers {r : ℕ} (hr : r ≤ 5) : ∀ P ∈ links, P ∈ earlier r ∨ Accepted (table r) r P := by
  interval_cases r
  · exact covers_0
  · exact covers_1
  · exact covers_2
  · exact covers_3
  · exact covers_4
  · exact covers_5


theorem root_mem {r : ℕ} (hr : r ≤ 5) : root r ∈ links := by
  interval_cases r <;> simp [root,priority,links]

end N16.Graph.LinkTable
