module
public import N16.Graph.Propagate.Query

/-! # Visible neighbours, remaining capacity and full rows -/
@[expose] public section
namespace N16.Graph.Fan
open N11.Circ CAP CAP.Wsos Finset
set_option maxHeartbeats 1500000

def seen (p : ℕ → Fin 16) (n : ℕ) := (range n).image p
def hidden (p : ℕ → Fin 16) (n : ℕ) := univ \ seen p n
noncomputable def indexAt (s i : ℕ) := dig (positions s) i
noncomputable def selected (p : ℕ → Fin 16) (s : ℕ) :=
  (range (count s)).image (fun i => p (indexAt s i))

variable {x : Family} {p : ℕ → Fin 16} {P : Patch} {r : ℕ} {rec : Record} {w s : ℕ}
    (a : Inputs x p P r rec)

theorem mem_seen {y : Fin 16} {n : ℕ} :
    y ∈ seen p n ↔ Labelled p n y := by simp [seen,Labelled]

theorem mem_hidden {y : Fin 16} {n : ℕ} :
    y ∈ hidden p n ↔ ¬Labelled p n y := by simp [hidden,mem_seen]

include a

theorem Inputs.seen_inj : Set.InjOn p (range P.n) :=
  fun i hi j hj e => a.fits.inj i j (mem_range.mp hi) (mem_range.mp hj) e

theorem Inputs.seen_card : (seen p P.n).card = P.n :=
  (card_image_of_injOn a.seen_inj).trans (card_range _)

theorem Inputs.hidden_card : (hidden p P.n).card = remaining P := by
  rw [hidden,card_sdiff_of_subset (subset_univ _),a.seen_card,card_univ,Fintype.card_fin];rfl

theorem Inputs.index_lt (hs : s < 2^P.n) {j : ℕ} (hj : j < count s) : indexAt s j < P.n :=
  (directory (hs.trans_le (Nat.pow_le_pow_right (by decide) a.small))).lt hs hj

theorem Inputs.selected_inj (hs : s < 2^P.n) :
    Set.InjOn (fun i => p (indexAt s i)) (range (count s)) := by
  intro i hi j hj e
  have g := directory (hs.trans_le (Nat.pow_le_pow_right (by decide) a.small))
  exact g.inj _ _ (mem_range.mp hi) (mem_range.mp hj)
    (a.fits.inj _ _ (a.index_lt hs (mem_range.mp hi)) (a.index_lt hs (mem_range.mp hj)) e)

theorem Inputs.selected_card (hs : s < 2^P.n) : (selected p s).card = count s :=
  (card_image_of_injOn (a.selected_inj hs)).trans (card_range _)

theorem Inputs.selected_iff (hs : s < 2^P.n) {y : Fin 16} :
    y ∈ selected p s ↔ ∃ j < P.n, tbit s j = true ∧ p j = y := by
  have g := directory (hs.trans_le (Nat.pow_le_pow_right (by decide) a.small))
  rw [selected,mem_image]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨_,a.index_lt hs (mem_range.mp hi),g.mem _ (mem_range.mp hi),e⟩
  · rintro ⟨j,hj,b,rfl⟩
    obtain ⟨i,hi,eq⟩ := g.complete j b
    exact ⟨i,mem_range.mpr hi,congrArg p eq⟩

theorem Inputs.visible (hw : w < P.n) :
    selected p (slot 16 rec.rows w) = neighbors x (p w) ∩ seen p P.n := by
  ext y
  rw [a.selected_iff (a.pad _ hw),mem_inter,mem_seen]
  constructor
  · rintro ⟨j,hj,h,rfl⟩
    rw [adjacency a.fits a.accurate.matrix hw hj] at h
    exact ⟨mem_filter.mpr ⟨mem_univ _,contacts_iff.mp h⟩,j,hj,rfl⟩
  · rintro ⟨hy,j,hj,rfl⟩
    refine ⟨j,hj,?_,rfl⟩
    rw [adjacency a.fits a.accurate.matrix hw hj]
    exact contacts_iff.mpr (mem_filter.mp hy).2

theorem Inputs.now_card (hw : w < P.n) :
    (neighbors x (p w) ∩ seen p P.n).card = dnow rec w := by
  rw [←a.visible hw]; exact a.selected_card (a.pad _ hw)

theorem Inputs.now_plus (hw : w < P.n) :
    dnow rec w + (neighbors x (p w) ∩ hidden p P.n).card = degree x (p w) := by
  rw [← a.now_card hw]
  have e : neighbors x (p w) ∩ hidden p P.n = neighbors x (p w) \ seen p P.n := by
    ext; simp [hidden]
  rw [e,card_inter_add_card_sdiff]; rfl

theorem Inputs.capacity (hw : w < P.n) : degree x (p w) ≤ dnow rec w + remaining P := by
  rw [←a.now_plus hw,←a.hidden_card]
  exact Nat.add_le_add_left (card_le_card inter_subset_right) _

theorem Inputs.exact_of_closed (hw : w < P.n) (hc : tbit P.closed w = true) :
    dnow rec w = degree x (p w) := by
  have h : neighbors x (p w) ⊆ seen p P.n :=
    fun y hy => mem_seen.mpr (a.fits.closed w hw hc y (mem_filter.mp hy).2.2)
  rw [←a.now_card hw,inter_eq_left.mpr h];rfl

theorem Inputs.all_seen (hw : w < P.n) (hc : dnow rec w = degree x (p w)) :
    selected p (slot 16 rec.rows w) = neighbors x (p w) := by
  rw [a.visible hw]
  exact eq_of_subset_of_card_le inter_subset_left (by rw [a.now_card hw,hc];exact le_rfl)

theorem Inputs.full (hw : w < P.n) (hc : dnow rec w = degree x (p w)) :
    FullAt x p P.n w := by
  intro y hy
  by_cases e : p w = y
  · exact ⟨w,hw,e⟩
  have eq := a.all_seen hw hc
  rw [a.visible hw] at eq
  have sub := inter_eq_left.mp eq
  exact mem_seen.mp (sub (mem_filter.mpr ⟨mem_univ _,e,hy⟩))

theorem Inputs.all_new (hw : w < P.n) (hc : dnow rec w + remaining P = degree x (p w))
    {y : Fin 16} (hy : ¬Labelled p P.n y) : tbit (maskOf x p P.n y) w = true := by
  have eq : neighbors x (p w) ∩ hidden p P.n = hidden p P.n := by
    refine eq_of_subset_of_card_le inter_subset_right ?_
    have h := a.now_plus hw
    rw [a.hidden_card]
    omega
  have h := mem_hidden.mpr hy
  rw [←eq] at h
  exact (maskOf_spec hw).mpr (mem_filter.mp (mem_inter.mp h).1).2.2

end N16.Graph.Fan
