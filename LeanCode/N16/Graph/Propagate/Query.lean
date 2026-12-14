module
public import N16.Graph.Propagate.Kernel
public import N16.Graph.LinkTable.Sound
public import Certificates.Estimates.Counts
public import N16.Crossing.NoFour

/-! # The table lookup for a row of an actual minimizing patch -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP

theorem reached_link {x : Family} (hx : Minimum x) (v : Fin 16) : Reaches x v links :=
  links_census hx.1.1 (fun i j ne => (hx.cap i j ne).le) hx.noFour hx.avoidsCones v
    (hx.degrees v).1 (hx.degrees v).2

structure Inputs (x : Family) (p : ℕ → Fin 16) (P : Patch) (r : ℕ) (rec : Record) : Prop where
  minimal : Minimum x
  rank : r ≤ 5
  avoid : Avoids x (LinkTable.earlier r)
  fits : Fits x p P
  accurate : Accurate P rec
  pad : ∀ i < P.n, slot 16 rec.rows i < 2 ^ P.n
  small : P.n ≤ 14

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record} {w : ℕ}

theorem Inputs.short (a : Inputs x p P r rec) (hw : w < P.n) :
    slot 16 rec.rows w < 2 ^ 14 :=
  (a.pad _ hw).trans_le (Nat.pow_le_pow_right (by decide) a.small)

theorem Inputs.partial (a : Inputs x p P r rec) (hw : w < P.n) :
    LinkTable.Partial x (p w) (dnow rec w)
      (induced rec.rows (positions (slot 16 rec.rows w)) (dnow rec w))
      (gather P.closed (positions (slot 16 rec.rows w)) (dnow rec w))
      (fun i => p (dig (positions (slot 16 rec.rows w)) i)) :=
  partial_link a.fits a.accurate.matrix hw (a.pad _ hw) (directory (a.short hw))

theorem Inputs.query (a : Inputs x p P r rec) (hw : w < P.n) :
    LinkTable.Result x (p w) (dnow rec w)
      (fun i => p (dig (positions (slot 16 rec.rows w)) i)) (qrow r P rec.rows w) :=
  LinkTable.sound a.rank (reached_link a.minimal _) a.avoid (a.partial hw)

theorem qrow_result (hx : Minimum x) (hr : r ≤ 5) (avoid : Avoids x (LinkTable.earlier r))
    (h : Fits x p P) (ha : Accurate P rec)
    (pad : ∀ i < P.n, slot 16 rec.rows i < 2 ^ P.n)
    (hn : P.n ≤ 14) (hw : w < P.n) :
    LinkTable.Result x (p w) (count (slot 16 rec.rows w))
      (fun i => p (dig (positions (slot 16 rec.rows w)) i)) (qrow r P rec.rows w) :=
  Inputs.query ⟨hx,hr,avoid,h,ha,pad,hn⟩ hw

end N16.Graph.Fan
