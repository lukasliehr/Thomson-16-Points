module

public import N16.Graph.Ranking

/-!
# A finite formulation of the last extension problem

All predicates on `Adj` below concern only 16 labels and finite data.
The bridge in both directions includes closure, the first vertex and
the secondary priority. In particular it does not posit a plane map.
-/

@[expose] public section

namespace N16.Graph
open N11.Circ Finset

abbrev Adj := Fin 16 → Fin 16 → Bool

noncomputable def contacts (X : Family) : Adj :=
  fun i j => decide (i ≠ j ∧ 3/10 ≤ inner ℝ (X i) (X j))

theorem contacts_iff {X : Family} {i j : Fin 16} :
    contacts X i j = true ↔ i ≠ j ∧ 3/10 ≤ inner ℝ (X i) (X j) :=
  decide_eq_true_iff

/-- An induced patch with the first label at v, using only a finite map.
For a closed row every neighbor in the larger graph is in the image. -/
def Matches (A : Adj) (v : Fin 16) (P : Patch) : Prop :=
  ∃ q : Fin P.n → Fin 16,
    Function.Injective q ∧ (∀ i, i.val = 0 → q i = v) ∧
    (∀ i j : Fin P.n, i ≠ j → adjG P.edges i j = A (q i) (q j)) ∧
    ∀ i : Fin P.n, tbit P.closed i = true → ∀ w, A (q i) w = true → ∃ j, q j = w

theorem matches_iff {X : Family} {v : Fin 16} {P : Patch} :
    Matches (contacts X) v P ↔ ∃ p, p 0 = v ∧ Fits X p P := by
  constructor
  · rintro ⟨q, hq,hzero,hadj,hclosed⟩
    let p : ℕ → Fin 16 := fun i => if h : i < P.n then q ⟨i,h⟩ else v
    have ep (i : ℕ) (hi : i < P.n) : p i = q ⟨i,hi⟩ := dif_pos hi
    refine ⟨p,?_,?_,?_,?_⟩
    · by_cases h : 0 < P.n
      · exact (ep _ h).trans (hzero _ rfl)
      · exact dif_neg h
    · intro i j hi hj e
      rw [ep _ hi, ep _ hj] at e
      exact congrArg Fin.val (hq e)
    · intro i j hi hj hij
      have h : (⟨i,hi⟩ : Fin P.n) ≠ ⟨j,hj⟩ := fun e => hij (congrArg Fin.val e)
      rw [ep _ hi, ep _ hj, hadj _ _ h, contacts_iff]
      exact and_iff_right (hq.ne h)
    · intro i hi hc w hw
      by_cases h : p i = w
      · exact ⟨i,hi,h⟩
      have h' := (contacts_iff (X := X)).mpr ⟨h,hw⟩
      rw [ep _ hi] at h'
      obtain ⟨j,hj⟩ := hclosed ⟨i,hi⟩ hc w h'
      exact ⟨j,j.isLt,(ep _ j.isLt).trans hj⟩
  · rintro ⟨p,rfl,hp⟩
    let q : Fin P.n → Fin 16 := fun i => p i
    have hi : Function.Injective q := fun i j e => Fin.ext (hp.inj i j i.isLt j.isLt e)
    refine ⟨q,hi,fun i h => congrArg p h,?_,?_⟩
    · intro i j h
      have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
      apply Bool.eq_iff_iff.mpr
      rw [contacts_iff, and_iff_right (hi.ne h)]
      exact hp.adj i j i.isLt j.isLt hne
    · intro i hc w hw
      obtain ⟨j,hj,e⟩ := hp.closed i i.isLt hc w (contacts_iff.mp hw).2
      exact ⟨⟨j,hj⟩,e⟩

def Free (A : Adj) (bad : List Patch) : Prop :=
  ∀ P ∈ bad, ∀ v, ¬ Matches A v P

theorem free_iff {X : Family} {bad : List Patch} :
    Free (contacts X) bad ↔ Avoids X bad := by
  constructor
  · rintro h P hm ⟨p,hp⟩
    exact h P hm (p 0) (matches_iff.mpr ⟨p,rfl,hp⟩)
  · intro h P hm v hv
    obtain ⟨p,_,hp⟩ := matches_iff.mp hv
    exact h P hm ⟨p,hp⟩

def adjacent (A : Adj) (v : Fin 16) : Finset (Fin 16) := univ.filter (fun j => A v j = true)
def deg (A : Adj) (v : Fin 16) : ℕ := (adjacent A v).card
def score (A : Adj) (v : Fin 16) : ℕ := ∑ w ∈ adjacent A v, deg A w

theorem adjacent_eq (X : Family) (v : Fin 16) : adjacent (contacts X) v = neighbors X v := by
  ext i
  simp [adjacent, neighbors, contacts_iff]

theorem deg_eq (X : Family) (v : Fin 16) : deg (contacts X) v = degree X v := by
  rw [deg, adjacent_eq, degree]

theorem score_eq (X : Family) (v : Fin 16) : score (contacts X) v = secondary X v := by
  simp only [score,secondary,adjacent_eq,deg_eq]

/-- A terminal of the prefix with the root orbit and its tie criterion. -/
def Seed (A : Adj) (cut : ℕ) (root : Patch) (earlier : List Patch) (layers : List Bank) : Prop :=
  Free A earlier ∧ ∃ v, Matches A v root ∧ (∀ w, Matches A w root → score A w ≤ score A v) ∧
    ∃ b ∈ layers, ∃ P ∈ b.patches, cut ≤ P.n ∧ Matches A v P

theorem ranked_seed {X : Family} {cut : ℕ} {root : Patch} {earlier : List Patch}
    {layers : List Bank} (hr : RankedFrontier cut X root earlier layers) :
    Seed (contacts X) cut root earlier layers := by
  obtain ⟨he,v,here,hb,B,hB,P,hP,ht,p,hv,hp⟩ := hr
  refine ⟨free_iff.mpr he,v,matches_iff.mpr here,?_,B,hB,P,hP,ht,matches_iff.mpr ⟨p,hv,hp⟩⟩
  intro w hw
  obtain ⟨q,rfl,hq⟩ := matches_iff.mp hw
  rw [score_eq, score_eq]
  exact hb q hq

/-- The contact matrix is a relabelling of a key in the table. -/
def InCatalogue (A : Adj) (catalogue : List ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16), ∃ k ∈ catalogue,
    ∀ i j : Fin 16, i ≠ j → edge k i j = A (σ i) (σ j)

theorem enumerates_of_matrices {catalogue : List ℕ}
    (h : ∀ X, Minimum X → InCatalogue (contacts X) catalogue) : Enumerates catalogue := by
  intro X hx
  obtain ⟨σ,k,hk,e⟩ := h X hx
  refine ⟨σ,k,hk,?_⟩
  intro i j hij
  rw [e i j hij, contacts_iff]
  exact and_iff_right (σ.injective.ne hij)

end N16.Graph
