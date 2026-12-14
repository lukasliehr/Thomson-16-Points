module
public import N16.Graph.Turbo.Skip
/-!
# Bounded-memory replay of a continuation

An imported subtree can only be used with an independently proved
Cleared theorem. A comparison of all seven numeric fields ensures it
applies to the exact state reached here.
-/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP Tail
set_option maxHeartbeats 1500000

inductive WildPart (r : Nat) where
  | proven (s : Snapshot) (h : Cleared r s)
  | leaf (proof : Proof)
  | test (which : Nat)
  | groups (n data values : Nat) (next : WildPart r)
  | finish (n masks count data : ℕ)
  | lone (next : WildPart r)
  | propagate (code : Nat) (next : WildPart r)
  | filter (code : Nat) (next : WildPart r)
  | prune (cnt entries : Nat) (next : WildPart r)
  | close (w : Nat) (next : WildPart r)
  | split (w m : Nat) (take leave : WildPart r)

namespace WildPart
variable {r : ℕ}

noncomputable def check : WildPart r → Snapshot → Bool
  | .proven u _, s => equal s u
  | .leaf p, s => rapid blockers complete r p s
  | .test w, s => !(Prune.passes r s w)
  | .groups n data values next, s => freeze (s.trim (Prune.batch s values data n)) next.check
  | .finish n masks count data, s => Nat.beq s.size 14 && subset s.rows (rowSet masks n) &&
      Prune.terminal complete s.patch s.matrix s.facts.edges s.facts.tri n masks count data
  | .lone next, s => Nat.blt s.size 14 && Nat.beq s.rows 1 && freeze (s.extend 0) next.check
  | .propagate code next, s => freeze (Pick.narrow r s code) next.check
  | .filter code next, s => freeze (s.keepRows (Pick.filter r s code)) next.check
  | .prune n data next, s => freeze (s.trim (removals blockers r s data n)) next.check
  | .close w next, s => Nat.blt w s.size && Nat.beq (s.hits w) 0 && freeze (s.shut w) next.check
  | .split w m take leave, s => cut s w m && freeze (s.extend m) take.check &&
      freeze (s.trim (pow m)) leave.check

theorem sound (p : WildPart r) {s : Snapshot} (h : p.check s = true) : Cleared r s := by
  induction p generalizing s with
  | proven u hu =>
    rw [check] at h
    exact Cleared.join (u:=u) (@hu) h
  | leaf p =>
    rw [check] at h
    exact Cleared.replay p h
  | test w =>
    intro X q keys ctx st
    rw [check,Prune.passes_ok (st.propagate_ok ctx).1] at h
    contradiction
  | groups n data values p ih =>
    rw [check,freeze_eq] at h
    intro X q keys ctx st
    exact ih h ctx (p := q) (st.trim fun _ hy => Prune.never_paid ctx st hy _ _ _)
  | finish n rows count data =>
    intro X p keys ctx st
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨σ,_,pres⟩ := st.fits.terminal
      (lt_of_lt_of_le (by decide : 0<11) st.large)
      (st.small.trans (by decide)) h.1.2
    obtain ⟨_,ok⟩ := ctx.eligible
    exact Tail.fastCheck_sound h.1.1 st.accurate.stats ok pres ctx.full ((Prune.terminal_eq _ _ _ _ _ _ _ _ _).symm.trans h.2)
  | lone p ih =>
    rw [check,Bool.and_eq_true,freeze_eq] at h
    exact Cleared.lone h.1 (ih h.2)
  | propagate code p ih =>
    rw [check,freeze_eq] at h
    intro X q keys ctx st
    exact ih h ctx (Pick.narrow_sound ctx st code)
  | filter code p ih =>
    rw [check,freeze_eq] at h
    intro X q keys ctx st
    exact ih h ctx (Pick.filter_sound ctx st code)
  | prune n payload p ih =>
    rw [check,freeze_eq] at h
    exact Cleared.prune n payload (ih h)
  | close w p ih =>
    rw [check,Bool.and_eq_true,freeze_eq] at h
    exact Cleared.close w h.1 (ih h.2)
  | split w m l u hl hu =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,freeze_eq,freeze_eq] at h
    exact Cleared.split w m h.1.1 (hl h.1.2) (hu h.2)

theorem discharge {P : Patch} (R : ℕ) (p : WildPart r)
    (h : (startOk P R && freeze (initial P R) p.check) = true) : Excluded r P := by
  rw [Bool.and_eq_true,freeze_eq] at h
  exact Excluded.start R h.1 (p.sound h.2)

#print axioms discharge
end WildPart
end N16.Graph.Fan


