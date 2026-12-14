module
public import N16.Precision.Projection
public import N16.Candidate.Cell
/-!
# A one-hundred-place enclosure in the Gram neighborhood

The lower endpoint follows from the quadratic comparison at a rational
configuration. Orthogonal alignment does not change the norm of the
tangential force, so the exact residual check applies in the rotation slice.
-/
@[expose] public section
noncomputable section
namespace N16.Precision
open Finset Analytic Local LData

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 800
set_option maxRecDepth 200000

theorem aligned :
    ∃ Z : Rows, NearP (rp dat) (toN Z) ∧ energy (toE Z) = energy Upper.competitor ∧
      (∀ i j, inner ℝ (toE Z i) (toE Z j) =
        inner ℝ (Upper.competitor i) (Upper.competitor j)) ∧
      ResidualBound (toN Z) δ := by
  have hv : Valid Upper.competitor := ⟨Upper.separation.unit,Upper.separation.inj⟩
  have hd : Upper.competitor ∈ Candidate.domain := ⟨hv.1,Candidate.incumbent⟩
  obtain ⟨A,hA,hN⟩ := aligned_near quadratic constants centers (ofE_sph hv)
    (confined_of_error (Candidate.small_error hd Upper.sublevel))
  let Z := alignC A (ofE Upper.competitor)
  have e : ∀ i, toE Z i = isometryOfMatrix A hA (Upper.competitor i) :=
    aligned_image A hA Upper.competitor
  have he : energy (toE Z) = energy Upper.competitor :=
    congruent_energy ⟨isometryOfMatrix A hA,Equiv.refl _,e⟩
  refine ⟨Z,hN,he,?_,residual_of_tangent (norm_toE Z ((onSphere_iff_dot Z).mpr hN.sph))
    (tangent.image (isometryOfMatrix A hA) e)⟩
  intro i j
  rw [e,e,LinearIsometryEquiv.inner_map_map]

theorem lower {x : Family} (hx : Valid x) (ht : InTube x) :
    endpoint < energy x := by
  obtain ⟨Z,hN,he,_,hr⟩ := aligned
  obtain ⟨Y,hy,hn⟩ := near_of_relabel quadratic constants centers hx ht
  have cmp := quantitative quadratic constants hN hn hr
  rw [←energy_eq_En Z ((onSphere_iff_dot Z).mpr hN.sph),
    ←energy_eq_En Y ((onSphere_iff_dot Y).mpr hn.sph),←energy_toE,←energy_toE,
    he,congruent_energy hy] at cmp
  have er : 64 * δ^2 < 1 / 10^104 := by norm_num [δ,forceScale]
  linarith only [cmp,er,lower_price,nsq_nonneg (dsub (toN Y) (toN Z))]

def ceiling : ℝ :=
  929116553025449436907236919239510421984524640414325946546451505413607622247605539241183186053785437647 / 10^100

set_option maxHeartbeats 0 in
private theorem tighter : N11.Circ.upperOk 16 380 Upper.pts Upper.rs
    9291165530254494369072369192395104219845246404143259465464515054136076222476055392411831860537854376469 (10^101) = true := by
  decide +kernel

theorem upper_price : energy Upper.competitor < ceiling := by
  refine lt_of_le_of_lt (N11.Circ.upper_sound tighter).2 ?_
  norm_num [ceiling]

theorem enclosure (h : PenalizedLocalization) {x : Family} (hx : Minimum x) :
    endpoint < energy x ∧ energy x < ceiling :=
  ⟨lower hx.1 (localization_of_penalty h _ hx),
    lt_of_le_of_lt (hx.2 Upper.competitor ⟨Upper.separation.unit,Upper.separation.inj⟩) upper_price⟩

/-- info: 'N16.Precision.enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enclosure

end N16.Precision
