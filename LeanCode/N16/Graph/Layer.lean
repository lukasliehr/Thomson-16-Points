module

public import N16.Graph.Extension

/-!
# Verifying extension rows with a distinguished first vertex

A row records either a forbidden subpattern or a retained one for the
closing case and for every possible neighbor mask. Retained patterns
keep label zero. An obstruction may use any subset of the labels.
The entire table of cases is evaluated with kernel reduction.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ N16.Cover CAP

/-- All analytic exclusions used by a layer. -/
def Avoids (X : Family) (bad : List Patch) : Prop :=
  ∀ P ∈ bad, ¬Realizes X P

/-- The selected vertex occurs at the first label, even across renumberings. -/
def Reaches (X : Family) (v : Fin 16) (targets : List Patch) : Prop :=
  ∃ P ∈ targets, ∃ p, p 0 = v ∧ Fits X p P

structure Row where
  pat : Patch
  focus : ℕ
  code : ℕ

def sources (rows : List Row) := rows.map Row.pat

/-- Entry layout. Bit 0 selects an exclusion. The next 15 bits select
a pattern. Two maps of 16 four-bit digits follow. -/
def excluded (e : ℕ) := tbit e 0
def number (e : ℕ) := Nat.land (Nat.shiftRight e 1) 32767
def direct (e : ℕ) := Nat.land (Nat.shiftRight e 16) 18446744073709551615
def reverseMap (e : ℕ) := Nat.shiftRight e 80

noncomputable def hit (bad target : List Patch) (Q : Patch) (e : ℕ) : Bool :=
  match (cond (excluded e) bad target)[number e]? with
  | none => false
  | some P => (excluded e || Nat.beq (dig (direct e) 0) 0) &&
      embeds P Q (direct e) (reverseMap e)

noncomputable def rowOk (bad target : List Patch) (R : Row) : Bool :=
  Nat.blt R.focus R.pat.n && Nat.blt R.pat.edges (Nat.shiftLeft 1 (pairs R.pat.n)) &&
    Nat.blt R.pat.closed (Nat.shiftLeft 1 R.pat.n) &&
    hit bad target (R.pat.close R.focus) (slot 144 R.code 0) &&
    every (fun s => cond (admissible R.pat R.focus s)
      (hit bad target (R.pat.add s) (slot 144 R.code (Nat.succ s))) true)
      (Nat.shiftLeft 1 R.pat.n)

noncomputable def rowsOk (bad target : List Patch) : List Row → Bool :=
  List.rec true (fun row _ ih => rowOk bad target row && ih)

variable {X : Family} {v : Fin 16} {bad target : List Patch}

theorem hit_sound {Q : Patch} {e : ℕ} (h : hit bad target Q e = true)
    (avoid : Avoids X bad) {p : ℕ → Fin 16} (hv : p 0 = v) (hq : Fits X p Q) :
    Reaches X v target := by
  unfold hit at h
  cases hlook : (cond (excluded e) bad target)[number e]? with
  | none => simp [hlook] at h
  | some P =>
    simp only [hlook, Bool.and_eq_true] at h
    have hp := embeds_sound h.2 hq
    have hm := List.mem_of_getElem? hlook
    cases ex : excluded e with
    | true =>
      rw [ex, cond_true] at hm
      exact False.elim (avoid P hm ⟨_, hp⟩)
    | false =>
      rw [ex, cond_false] at hm
      have f := h.1
      rw [ex, Bool.false_or] at f
      exact ⟨P, hm, _, (congrArg p (Nat.eq_of_beq_eq_true f)).trans hv, hp⟩

theorem row_sound {R : Row} (h : rowOk bad target R = true) (avoid : Avoids X bad)
    {p : ℕ → Fin 16} (hv : p 0 = v) (hp : Fits X p R.pat) :
    Reaches X v target := by
  unfold rowOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hw, he⟩, hc⟩, hclose⟩, hgrow⟩ := h
  change R.pat.edges < 1 <<< pairs R.pat.n at he
  change R.pat.closed < 1 <<< R.pat.n at hc
  rw [Nat.one_shiftLeft] at he hc
  by_cases hh : FullAt X p R.pat.n R.focus
  · exact hit_sound hclose avoid hv (hp.close hh)
  · unfold FullAt at hh
    push Not at hh
    obtain ⟨y, hy, hn⟩ := hh
    have hadm := hp.admissible hw hn hy
    have hs : maskOf X p R.pat.n y < Nat.shiftLeft 1 R.pat.n := by
      change maskOf X p R.pat.n y < 1 <<< R.pat.n
      rw [Nat.one_shiftLeft]
      exact nbCode_lt _ _
    have hhit := (every_iff _ _).mp hgrow _ hs
    rw [hadm, cond_true] at hhit
    have hzero : pushLabel p R.pat.n y 0 = v := by
      rw [pushLabel, if_pos (Nat.zero_lt_of_lt hw), hv]
    exact hit_sound hhit avoid hzero (hp.add hn he hc)

theorem rows_sound {rows : List Row} (h : rowsOk bad target rows = true)
    (avoid : Avoids X bad) (hr : Reaches X v (sources rows)) : Reaches X v target := by
  induction rows with
  | nil => simp [Reaches, sources] at hr
  | cons r rs ih =>
    change (rowOk bad target r && rowsOk bad target rs) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨P, hm, p, hv, hp⟩ := hr
    change P ∈ r.pat :: sources rs at hm
    rcases List.mem_cons.mp hm with heq | hm
    · subst P
      exact row_sound h.1 avoid hv hp
    · exact ih h.2 ⟨P, hm, p, hv, hp⟩

theorem advance {rows : List Row} {ends next : List Patch}
    (h : rowsOk bad (ends ++ next) rows = true)
    (avoid : Avoids X bad) (hr : Reaches X v (sources rows)) :
    Reaches X v ends ∨ Reaches X v next := by
  obtain ⟨P, hm, p, hv, hp⟩ := rows_sound h avoid hr
  rcases List.mem_append.mp hm with he | hn
  · exact Or.inl ⟨P,he,p,hv,hp⟩
  · exact Or.inr ⟨P,hn,p,hv,hp⟩

theorem initial_reaches (X : Family) (v : Fin 16) :
    Reaches X v [⟨1, 0, 0⟩] := by
  refine ⟨_, List.mem_singleton_self _, fun _ => v, rfl, ?_, ?_, ?_⟩
  · intro a b ha hb _
    change a < 1 at ha
    change b < 1 at hb
    omega
  · intro a b ha hb hab
    change a < 1 at ha
    change b < 1 at hb
    omega
  · intro a ha hc
    change a < 1 at ha
    have : a = 0 := by omega
    subst a
    contradiction

end N16.Graph
