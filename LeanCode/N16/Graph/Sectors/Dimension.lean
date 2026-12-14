module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting regions by incidence over the two-element field

The only geometric premise in the dimension argument is that a cycle is
a difference of face values. No linear choice of such values is needed.
-/

@[expose] public section

namespace N16.Graph.Sectors
open Finset Module
abbrev Bit := ZMod 2

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [DecidableEq V]

def boundary (s t : E → V) : (E → Bit) →ₗ[Bit] (V → Bit) where
  toFun z v := ∑ e, ((if s e = v then z e else 0) - (if t e = v then z e else 0))
  map_add' x y := by
    funext v
    rw [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring

def difference (l r : E → F) : (F → Bit) →ₗ[Bit] (E → Bit) where
  toFun f e := f (l e) - f (r e)
  map_add' x y := by funext e; simp only [Pi.add_apply]; ring
  map_smul' c z := by funext e; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem boundary_zero (s t : E → V) (w : E → Bit) :
    ∑ v, boundary s t w v = 0 := by
  change (∑ v, ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))) = 0
  rw [sum_comm]
  exact sum_eq_zero fun e _ => by simp [sum_sub_distrib]

/-- Euler's lower bound on the number of face classes, from the potential
property. This also applies to disconnected graphs. -/
theorem incidence_lower (s t : E → V) (l r : E → F) (v₀ : V) (f₀ : F)
    (pot : ∀ z, boundary s t z = 0 → ∃ p : F → Bit, ∀ e, p (l e) - p (r e) = z e) :
    Fintype.card E + 2 ≤ Fintype.card V + Fintype.card F := by
  have hnot : LinearMap.range (boundary s t) ≠ ⊤ := by
    intro ht
    obtain ⟨z,hz⟩ := LinearMap.range_eq_top.mp ht (fun w => if w = v₀ then 1 else 0)
    have h := boundary_zero s t z
    rw [hz] at h
    simp at h
  have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnot)
  rw [finrank_top,finrank_pi] at h₁
  have inc : LinearMap.ker (boundary s t) ≤ LinearMap.range (difference l r) := by
    intro z hz
    obtain ⟨p,hp⟩ := pot z (LinearMap.mem_ker.mp hz)
    exact ⟨p,funext hp⟩
  have h₂ := Submodule.finrank_mono inc
  have h₃ : 0 < finrank Bit (LinearMap.ker (difference l r)) := by
    apply Module.finrank_pos_iff.mpr
    let u : F → Bit := fun _ => 1
    have hu : u ∈ LinearMap.ker (difference l r) :=
      LinearMap.mem_ker.mpr (funext fun _ => sub_self _)
    refine ⟨⟨⟨u,hu⟩,0,?_⟩⟩
    intro h
    exact one_ne_zero (show (1 : Bit) = 0 from congrArg (fun a : LinearMap.ker (difference l r) => a.val f₀) h)
  have he := (boundary s t).finrank_range_add_finrank_ker
  have hf := (difference l r).finrank_range_add_finrank_ker
  rw [finrank_pi] at he hf
  omega

end N16.Graph.Sectors
