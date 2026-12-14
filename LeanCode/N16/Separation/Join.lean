module

public import N16.Separation.Layer

/-! # Composition of the small, independent rectangle checks -/

@[expose] public section

namespace N16.Separation.Fast

theorem joinX {rows : List Row} {l r : Tree} {x y : Window}
    (hl : check rows l x.left y = true) (hr : check rows r x.right y = true) :
    check rows (.cut true l r) x y = true := by
  rw [check, Bool.and_eq_true]
  exact ⟨hl,hr⟩

theorem joinY {rows : List Row} {l r : Tree} {x y : Window}
    (hl : check rows l x y.left = true) (hr : check rows r x y.right = true) :
    check rows (.cut false l r) x y = true := by
  rw [check, Bool.and_eq_true]
  exact ⟨hl,hr⟩

theorem layer {s : Slice} {x y : Window} (hs : shape s = true)
    (ht : check s.rows s.tree x y = true) : positive x y s = true := by
  rw [positive, Bool.and_eq_true]
  exact ⟨hs,ht⟩

end N16.Separation.Fast
