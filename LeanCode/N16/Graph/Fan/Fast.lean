module
public import N16.Graph.Fan.Seed
/-!
# Strict versions of the projection operations

Every use of hold evaluates a natural-number argument before entering the
continuation. This changes sharing during reduction. The equations below
prove that the accepted statements are unchanged.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Tail
set_option maxHeartbeats 1500000

noncomputable def freeze (s : Snapshot) (f : Snapshot → Bool) : Bool :=
  strict s.size fun n =>
  strict s.patch.edges fun g =>
  strict s.patch.closed fun c =>
  strict s.facts.rows fun R =>
  strict s.facts.edges fun m =>
  strict s.facts.tri fun t =>
  strict s.rows fun rows => f ⟨⟨n,g,c⟩,⟨R,m,t⟩,rows⟩

theorem freeze_eq (s : Snapshot) (f : Snapshot → Bool) : freeze s f = f s := rfl

noncomputable def query (r : Nat) (P : Patch) (R w : Nat) :=
  hold (slot 16 R w) fun s => hold (positions s) fun ids => hold (count s) fun d =>
    hold (induced R ids d) fun g => hold (gather P.closed ids d) fun z =>
      LinkTable.lookup (LinkTable.table r) d g z

theorem query_eq (r : Nat) (P : Patch) (R w : Nat) :
    query r P R w = qrow r P R w := rfl

noncomputable def rolled (n s t : ℕ) :=
  hold s fun v => hold t fun k => hold (count v) fun d =>
    hold (positions v) fun pos => steps n d pos k d

theorem rolled_eq (n s t : ℕ) : rolled n s t = spread n s t := rfl

noncomputable def tacticRow (r : Nat) (P : Patch) (R need w D : Nat) :=
  hold (stripe w P.n) fun col =>
  cond (tbit P.closed w) (without D col)
    (Nat.land (keep P.n w P.closed need D)
      (Nat.lor (without (all P.n) col)
        (rolled P.n (slot 16 R w) (LinkTable.next (query r P R w)))))

theorem tacticRow_eq (r : Nat) (P : Patch) (R need w D : Nat) :
    tacticRow r P R need w D = amend r P R need w D := rfl

noncomputable def traverse (r : Nat) (P : Patch) (R need D : Nat) : Nat → Nat :=
  Nat.rec D (fun w z => hold z (tacticRow r P R need w))

theorem traverse_eq (r : Nat) (P : Patch) (R need D k : Nat) :
    traverse r P R need D k = pass r P R need D k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change hold (traverse r P R need D k) (tacticRow r P R need k) = _
    rw [ih]
    rfl

noncomputable def screen (r : Nat) (s : Snapshot) :=
  hold (mandatory r s.patch s.facts) fun need =>
    traverse r s.patch s.matrix need (Nat.land s.rows (room s.size)) s.size

theorem screen_eq (r : Nat) (s : Snapshot) : screen r s = s.gate r := by
  rw [screen,hold_eq,traverse_eq]
  rfl

noncomputable def denied (lib : Library) (P : Patch) (R t : ℕ) : Bool :=
  strict (index t) fun i => strict (lib i) fun c =>
    accepts c (network R t) && subset (care c) (network (knownMask P) t)

noncomputable def gone (lib : Library) (r : Nat) (s : Snapshot) (m hint : Nat) : Bool :=
  cond (Nat.beq hint 0) (!(rowOk r s.size s.matrix m))
    (cond (Nat.blt hint 16777216) (invalid s.patch s.matrix m hint)
      (Nat.blt s.size 14 && denied lib (s.patch.add m) (insert s.size s.matrix m) hint))

noncomputable def removals (lib : Library) (r : Nat) (s : Snapshot) (payload : Nat) : Nat → Nat :=
  Nat.rec 0 fun i a => Nat.lor a (hold (slot 88 payload i) fun z =>
    hold (Nat.land z 16383) fun m => hold (Nat.shiftRight z 14) fun h =>
      cond (gone lib r s m h) (pow m) 0)

theorem removals_eq (lib : Library) (r : Nat) (s : Snapshot) (payload k : Nat) :
    removals lib r s payload k = erasures lib r s payload k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.lor (removals lib r s payload k) _ = _
    rw [ih]
    rfl

noncomputable def settle (lib : Library) (R x y t : ℕ) :=
  strict (index t) fun i => strict (lib i) fun card =>
    accepts card (network (board R (slot 16 x (lane t)) (slot 16 y (lane t)) (lastEdge t)) t)

noncomputable def receipts (lib : Library) (R x y data : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i z =>
    Nat.lor z (hold (slot 96 data i) fun t =>
      cond (settle lib R x y t) (Nat.shiftLeft 1 (code (lane t) (lastEdge t))) 0)

theorem receipts_eq (lib : Library) (R x y data k : ℕ) :
    receipts lib R x y data k = paid lib R x y data k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.lor (receipts lib R x y data k) _ = _
    rw [ih]
    rfl

noncomputable def finish (lib : Library) (s : Snapshot) (n masks count data : ℕ) :=
  strict (left n masks) fun x => strict (right n masks) fun y =>
  strict (targets s.patch s.matrix s.facts.edges s.facts.tri (Tail.size n) x y) fun z =>
    Nat.beq (Nat.land z (receipts lib s.matrix x y data count)) z

theorem finish_eq (lib : Library) (s : Snapshot) (n masks count data : ℕ) :
    finish lib s n masks count data =
      Tail.check lib s.patch s.matrix s.facts.edges s.facts.tri n masks count data := by
  rw [finish,strict_eq,strict_eq,strict_eq,receipts_eq]
  rfl

noncomputable def rapid (lib last : Library) (r : Nat) : Proof → Snapshot → Bool
  | .impossible, s => !(valid r s.patch s.facts)
  | .block t, s => denied lib s.patch s.matrix t
  | .forbid t, s => invalidNow s.patch s.matrix t
  | .empty, s => Nat.beq s.rows 0
  | .lone next, s => Nat.blt s.size 14 && Nat.beq s.rows 1 && freeze (s.extend 0) (rapid lib last r next)
  | .propagate next, s => freeze (s.next r) (rapid lib last r next)
  | .filter next, s => freeze (s.keepRows (screen r s)) (rapid lib last r next)
  | .prune n data next, s => freeze (s.trim (removals lib r s data n)) (rapid lib last r next)
  | .close w next, s => Nat.blt w s.size && Nat.beq (s.hits w) 0 &&
      freeze (s.shut w) (rapid lib last r next)
  | .split w m take leave, s => cut s w m && freeze (s.extend m) (rapid lib last r take) &&
      freeze (s.trim (pow m)) (rapid lib last r leave)
  | .finish n masks count data, s => Nat.beq s.size 14 && subset s.rows (rowSet masks n) &&
      finish last s n masks count data

theorem rapid_eq (lib last : Library) (r : ℕ) (pr : Proof) (s : Snapshot) :
    rapid lib last r pr s = verify lib last r pr s := by
  induction pr generalizing s <;>
    simp only [rapid,verify,freeze_eq,screen_eq,removals_eq,finish_eq, *]
  <;> rfl

noncomputable def execute (r : Nat) (P : Patch) (R : Nat) (pr : Proof) :=
  Nat.beq P.n 11 && Nat.blt P.edges (pow (pairs P.n)) && Nat.blt P.closed (pow P.n) &&
    fitsBoard P R && freeze ⟨P,prepare P R,all P.n⟩ (rapid blockers complete r pr)

theorem execute_eq (r : Nat) (P : Patch) (R : Nat) (pr : Proof) :
    execute r P R pr = run r P R pr := by rw [execute,freeze_eq,rapid_eq]; rfl

end N16.Graph.Fan
