module
public import N16.Graph.Fan.Matrix
/-! # Edge and triangle counts under insertion -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos Finset
set_option maxHeartbeats 1500000

noncomputable def newEdges (n s : ℕ) :=
  sumN (fun i => cond (tbit s i) 1 0) n

noncomputable def newTriangles (P : Patch) (s : ℕ) :=
  sumN (fun j => cond (tbit s j)
    (sumN (fun i => cond (adjG P.edges i j && tbit s i) 1 0) j) 0) P.n

theorem edges_old {P : Patch} {s : ℕ} (h : P.edges < 2 ^ pairs P.n) :
    Tail.edges (P.add s) = Tail.edges P + newEdges P.n s := by
  unfold Tail.edges
  rw [show (P.add s).n=P.n+1 from rfl,sum_range_succ]
  refine congrArg₂ (·+·) ?_ ?_
  · refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    rw [add_old h hl.ne (hl.trans hu) hu]
  · rw [newEdges,sumN_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [add_high h (mem_range.mp hi)]
    cases tbit s i <;> rfl

theorem triangles_old {P : Patch} {s : ℕ} (h : P.edges < 2 ^ pairs P.n) :
    Tail.triangles (P.add s) = Tail.triangles P + newTriangles P s := by
  unfold Tail.triangles
  rw [show (P.add s).n=P.n+1 from rfl,sum_range_succ]
  refine congrArg₂ (·+·) ?_ ?_
  · refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have hab := mem_range.mp hi
    have hbc := mem_range.mp hj
    have hc := mem_range.mp hk
    have hb := hbc.trans hc
    have ha := hab.trans hb
    rw [add_old h hab.ne ha hb,add_old h (hab.trans hbc).ne ha hc,add_old h hbc.ne hb hc]
  · rw [newTriangles,sumN_eq]
    refine sum_congr rfl fun j hj => ?_
    have hb := mem_range.mp hj
    cases t : tbit s j
    · simp [add_high h hb,t]
    · rw [cond_true,sumN_eq]
      refine sum_congr rfl fun i hi => ?_
      have hl := mem_range.mp hi
      have ha := hl.trans hb
      rw [add_old h hl.ne ha hb,add_high h ha,add_high h hb,t,Bool.and_true]
      cases adjG P.edges i j && tbit s i <;> rfl

structure Record where
  rows : ℕ
  edges : ℕ
  tri : ℕ

def Record.empty : Record := ⟨0,0,0⟩

noncomputable def Record.push (r : Record) (P : Patch) (s : ℕ) : Record :=
  ⟨insert P.n r.rows s, Nat.add r.edges (newEdges P.n s), Nat.add r.tri (newTriangles P s)⟩

structure Accurate (P : Patch) (r : Record) : Prop where
  clean : Clean P.n r.rows
  matrix : Matrix P r.rows
  edges : r.edges = Tail.edges P
  triangles : r.tri = Tail.triangles P

theorem Accurate.stats {P : Patch} {r : Record} (h : Accurate P r) :
    Tail.Stats P r.rows r.edges r.tri := ⟨h.matrix,h.edges,h.triangles⟩

theorem Accurate.push {P : Patch} {r : Record} (h : Accurate P r)
    (hn : P.n < 15) (he : P.edges < 2^pairs P.n) {s : ℕ} (hs : s < 2^P.n) :
    Accurate (P.add s) (r.push P s) := by
  refine ⟨h.clean.add hn hs,h.matrix.add h.clean hn he hs,?_,?_⟩
  · rw [edges_old he,←h.edges]
    rfl
  · rw [triangles_old he,←h.triangles]
    rfl

theorem Accurate.close {P : Patch} {r : Record} (h : Accurate P r) (w : ℕ) :
    Accurate (P.close w) r := ⟨h.clean,h.matrix,h.edges,h.triangles⟩

end N16.Graph.Fan
