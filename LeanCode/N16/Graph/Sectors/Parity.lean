module
public import N16.Graph.Sectors.Order

/-!
# Integrating the endpoint and corner terms of a crossing identity
-/

@[expose] public section

namespace N16.Graph.Sectors
open Finset

theorem twice (b : Bit) : b + b = 0 := by
  rw [← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

theorem sub_is_add (a b : Bit) : a - b = a + b := by
  rw [sub_eq_iff_eq_add, add_assoc,twice,add_zero]

theorem eq_of_zero (a b : Bit) (h : a+b=0) : a=b := by
  rwa [← sub_is_add,sub_eq_zero] at h

theorem exchange (a b c d : Bit) (h : a+b=c+d) : a+c=b+d := by
  have hh := congrArg (fun x => x+(b+c)) h
  change a+b+(b+c)=c+d+(b+c) at hh
  rwa [show a+b+(b+c)=a+c by rw [add_assoc, ← add_assoc b b, twice, zero_add],
       show c+d+(b+c)=b+d by
         rw [show c+d+(b+c)=c+c+(b+d) by ac_rfl,twice,zero_add]] at hh

variable {A : Adj}

def endpoint (v : V) (f : V → Bit) (e : Edge A) : Bit :=
  (if start e = v then f (stop e) else 0) +
  (if stop e = v then f (start e) else 0)

def trace (z : Edge A → Bit) (v : V) (f : V → Bit) : Bit :=
  ∑ e, endpoint v f e * z e

def single (w u : V) : Bit := if u=w then 1 else 0

def EvenFlow (z : Edge A → Bit) : Prop := boundary start stop z = 0

variable {z : Edge A → Bit}

theorem even_row (hz : EvenFlow z) (v : V) : trace z v (fun _ => 1) = 0 := by
  have e : boundary start stop z v = 0 := congrFun hz v
  change (∑ e, ((if start e = v then z e else 0) - (if stop e = v then z e else 0))) = 0 at e
  simpa only [trace,endpoint,add_mul,ite_mul,one_mul,zero_mul,sub_is_add] using e

theorem weighted_endpoints (hz : EvenFlow z) (f : V → Bit) :
    ∑ e, (f (start e) + f (stop e)) * z e = 0 := by
  have eq : ∑ v, f v * boundary start stop z v = 0 :=
    sum_eq_zero fun v _ => by rw [show boundary start stop z v = 0 from congrFun hz v,mul_zero]
  change (∑ v, f v * ∑ e,
    ((if start e = v then z e else 0) - (if stop e = v then z e else 0))) = 0 at eq
  simp only [mul_sum] at eq
  rw [sum_comm] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun e _ => ?_
  simp [sub_is_add,mul_add,sum_add_distrib,add_mul]

theorem trace_add (z : Edge A → Bit) (v : V) (f g : V → Bit) :
    trace z v (fun w => f w + g w) = trace z v f + trace z v g := by
  unfold trace
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold endpoint
  split_ifs <;> ring

theorem trace_congr (s : Simple A) (z : Edge A → Bit) (v : V) {f g : V → Bit}
    (h : ∀ w ∈ adjacent A v, f w = g w) : trace z v f = trace z v g := by
  refine sum_congr rfl fun e _ => ?_
  have h₁ : A (start e) (stop e) = true := e.val.property
  have h₂ : A (stop e) (start e) = true := (s.sym _ _).trans h₁
  unfold endpoint
  by_cases a : start e = v
  · have ne : stop e ≠ v := by
      rw [← a]; exact (dart_ne s e.val).symm
    rw [if_pos a,if_pos a, if_neg ne,if_neg ne,
      h _ (mem_filter.mpr ⟨mem_univ _,a ▸ h₁⟩)]
  · by_cases b : stop e = v
    · rw [if_neg a,if_neg a, if_pos b,if_pos b,
        h _ (mem_filter.mpr ⟨mem_univ _,b ▸ h₂⟩)]
    · simp [a,b]

theorem complement (s : Simple A) (hz : EvenFlow z) (v : V) {f g : V → Bit}
    (h : ∀ w ∈ adjacent A v, f w + g w = 1) : trace z v f = trace z v g :=
  eq_of_zero _ _ ((trace_add _ _ _ _).symm.trans ((trace_congr s z v h).trans (even_row hz v)))

theorem single_flip (z : Edge A → Bit) (u v : V) :
    trace z v (single u) = trace z u (single v) := by
  refine sum_congr rfl fun e _ => ?_
  unfold endpoint single
  simp only [← ite_and, and_comm]
  rw [add_comm]

theorem single_weight (z : Edge A → Bit) (e : Edge A) :
    trace z (start e) (single (stop e)) = z e := by
  unfold trace
  rw [sum_eq_single e]
  · have ne : stop e ≠ start e := (show start e < stop e from e.property).ne'
    simp [endpoint,single,ne]
  · intro a _ hne
    have hh : ¬ (start a = start e ∧ stop a = stop e) :=
      fun h => hne (Subtype.ext (dart_ext h.1 h.2))
    have hg : ¬ (start a = stop e ∧ stop a = start e) := by
      rintro ⟨hs,ht⟩
      have h : start a < stop a := a.property
      rw [hs,ht] at h
      exact h.not_ge (show start e < stop e from e.property).le
    unfold endpoint single
    split_ifs <;> simp_all
  · simp

end N16.Graph.Sectors
