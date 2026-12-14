module
public import N16.Separation.Star3Kernel
public import N16.Separation.Net.Main
public import N16.NetLink.Sound
public import N11.ParallelResearch1.Circ.Sound

/-!
# From a verified control net to the circular triple bound

The integer representation and magnitude bounds follow the circular
checker. Here the last comparison uses a lower Bernstein net on the
physical Gram region.
-/
set_option maxHeartbeats 2500000
@[expose] public section
namespace N16.Separation.Star3
open CAP CAP.Wsos N11.Circ MvPolynomial

theorem ty {P : Params} {T : Ty} {Q : Net.Params} {x K J : ℕ} {R G : NetLink.Lift}
    (hs : slackOk P T Q x K R = true) (hd : detOk P T Q x J G = true)
    (hwts : T.weights = [domainWeight]) (hnet : Net.Verified Q x) : TyHolds2 P T := by
  intro a b c ha hb hc hg
  rw [slackOk, Bool.and_eq_true] at hs
  rw [detOk, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
  have hflags := hs.1
  set pM := Nat.shiftLeft 1 (Nat.mul P.W P.slots) with hpM
  set mM := Nat.sub pM 1 with hmM
  have hM : Mod P pM mM := mod_of P
  obtain ⟨hpar, hbu, hbv, hbt, hs1, hs2, hs3, hr1, hr2, hr3, hwok⟩ := (flags_iff P T).mp hflags
  obtain ⟨hk1, hk, hslots, hD, hG, hP, hw1, hw⟩ := (paramsOk_iff P).mp hpar
  obtain ⟨_, hl1, hR1⟩ := (shareOk_iff P T.s1).mp hs1
  obtain ⟨_, hl2, hR2⟩ := (shareOk_iff P T.s2).mp hs2
  obtain ⟨_, hl3, hR3⟩ := (shareOk_iff P T.s3).mp hs3
  have hdD : P.d ≤ P.D := by omega
  -- the variables
  set u := aff pM mM T.bu (Nat.shiftLeft 1 P.W) with hu_def
  set v := aff pM mM T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1)) with hv_def
  set t := aff pM mM T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2)) with ht_def
  set uP : Poly := affV T.bu (X 0) with huP
  set vP : Poly := affV T.bv (X 1) with hvP
  set tP : Poly := affV T.bt (X 2) with htP
  have hu : Rep P u uP := aff_rep hM T.bu (rep_X0 P)
  have hv : Rep P v vP := aff_rep hM T.bv (rep_X1 P)
  have ht : Rep P t tP := aff_rep hM T.bt (rep_X2 P)
  have bu : Bd uP (2 ^ P.m) 1 := aff_bd T.bu hbu 0
  have bv : Bd vP (2 ^ P.m) 1 := aff_bd T.bv hbv 1
  have bt : Bd tP (2 ^ P.m) 1 := aff_bd T.bt hbt 2
  -- the parts of the residual
  have hsh1 : Rep P (shareVal P pM mM 1 T.s1 u (pows mM u (Nat.succ P.D) 1)) (shareV P (EP P) uP T.s1) := by
    have := shareVal_rep hM hu hdD hG T.s1 hl1 hR1 1
    rwa [Nat.cast_one, one_mul] at this
  have hsh2 : Rep P (shareVal P pM mM 1 T.s2 v (pows mM v (Nat.succ P.D) 1)) (shareV P (EP P) vP T.s2) := by
    have := shareVal_rep hM hv hdD hG T.s2 hl2 hR2 1
    rwa [Nat.cast_one, one_mul] at this
  have hsh3 : Rep P (shareVal P pM mM 1 T.s3 t (pows mM t (Nat.succ P.D) 1)) (shareV P (EP P) tP T.s3) := by
    have := shareVal_rep hM ht hdD hG T.s3 hl3 hR3 1
    rwa [Nat.cast_one, one_mul] at this
  have hro1 := rootedVal2_rep hM hu hv ht hdD T.r1 hr1
  have hro2 := rootedVal2_rep hM hu ht hv hdD T.r2 hr2
  have hro3 := rootedVal2_rep hM hv ht hu hdD T.r3 hr3
  set RP : Poly := lamV2 P T (EP P) uP vP tP - C (((T.c2p : ℕ) : ℤ) - ((T.c2n : ℕ) : ℤ)) with hRP
  have hres : Rep P (remainder P T) RP := by
    have hA := (((Rep.smul (T.s2.mult * T.s3.mult) hsh1).add (Rep.smul (T.s1.mult * T.s3.mult) hsh2)).add
      (Rep.smul (T.s1.mult * T.s2.mult) hsh3)).add (Rep.natCast T.c2n)
    have hB := ((((Rep.smul (2 * (T.s1.mult * T.s2.mult * T.s3.mult)) (((hro1.add hro2).add hro3).land hM)).shiftLeft
      P.aF).add (Rep.natCast T.c2p))).add (Rep.zero (P := P))
    refine (hA.subM hM hB).congr ?_
    rw [hRP]
    unfold lamV2
    rw [C_two_pow, map_sub]
    simp only [C_natCast']
    push_cast
    ring
  have bRP : Bd RP ((T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
        + T.s1.mult * T.s2.mult * nShare P T.s3)
      + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted2 P)) + T.c2p + T.c2n
      + nWeightsGo P T.weights 0) P.D := by
    have b1 := shareV_bd hD hG hP bu T.s1 hl1 hR1
    have b2 := shareV_bd hD hG hP bv T.s2 hl2 hR2
    have b3 := shareV_bd hD hG hP bt T.s3 hl3 hR3
    have c1 := rootedV2_bd hD hG bu bv bt T.r1 hr1
    have c2 := rootedV2_bd hD hG bu bt bv T.r2 hr2
    have c3 := rootedV2_bd hD hG bv bt bu T.r3 hr3
    have hlam : Bd (lamV2 P T (EP P) uP vP tP)
        ((T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
          + T.s1.mult * T.s2.mult * nShare P T.s3)
        + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted2 P))) P.D := by
      unfold lamV2
      have s1 := ((Bd.smul (T.s2.mult * T.s3.mult) b1).add (Bd.smul (T.s1.mult * T.s3.mult) b2)).add
        (Bd.smul (T.s1.mult * T.s2.mult) b3)
      have r1 := (Bd.smul (2 * (T.s1.mult * T.s2.mult * T.s3.mult)) ((c1.add c2).add c3))
      have r2 := (bd_two_pow P.aF).mul r1
      rw [zero_add] at r2
      refine ((s1.sub r2).mono (le_of_eq ?_) le_rfl).congr ?_
      · ring
      · simp only [C_natCast']
        ring
    have hc : Bd (C (((T.c2p : ℕ) : ℤ) - ((T.c2n : ℕ) : ℤ)) : Poly) (T.c2p + T.c2n) P.D := by
      have := ((Bd.natCast T.c2p).sub (Bd.natCast T.c2n)).mono le_rfl (Nat.zero_le P.D)
      rwa [← map_sub] at this
    exact (hlam.sub hc).mono (by rw [← Nat.add_assoc _ T.c2p T.c2n]; exact Nat.le_add_right _ _) le_rfl

  have bRP' : Bd RP (bound2 P T 0 0) P.D := by
    refine bRP.mono ?_ le_rfl
    rw [bound2_eq]
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
  let GM := - genV (EP P) uP vP tP detGen
  have hgm : Rep P (minusDet P T) GM := by
    refine Rep.congr (Rep.subM hM Rep.zero (gen_rep hM hu hv ht detGen)) ?_
    exact zero_sub _
  have bgm : Bd GM (nGen P detGen) P.D := by
    rw [nGen_eq]
    exact (genV_bd (P := P) bu bv bt detGen.deg detGen.terms
      (by decide +kernel)).neg.mono le_rfl hd.1.1
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  have go {f : ℕ} {F : Poly} {N : ℕ} {g : Bool} {L : ℕ} {V : NetLink.Lift}
      (hF : Rep P f F) (hN : Bd F N P.D) (hB : NetLink.bridge P Q x g f N L V = true) :
      (L:ℝ) * Net.net Q x g ((a+1)/2) ((b+1)/2) ((c+1)/2) ≤ rv a b c F := by
    have hh := NetLink.bridge_sound hF hN hB ((a+1)/2) ((b+1)/2) ((c+1)/2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show 2*((a+1)/2)-1=a by ring, show 2*((b+1)/2)-1=b by ring,
      show 2*((c+1)/2)-1=c by ring] at hh
    exact hh
  have he := rv_EP P a b c
  have hρu : rv a b c uP = affV T.bu a := by rw [huP,map_affV,rv_X0]
  have hρv : rv a b c vP = affV T.bv b := by rw [hvP,map_affV,rv_X1]
  have hρt : rv a b c tP = affV T.bt c := by rw [htP,map_affV,rv_X2]
  have gm : rv a b c GM ≤ 0 := by
    unfold GM
    rw [map_neg,map_genV,he,hρu,hρv,hρt,neg_nonpos]
    exact hg domainWeight (by rw [hwts];simp) detGen (by simp [domainWeight])
  have hj : (0:ℝ) < J := Nat.cast_pos.mpr hd.1.2
  have g : Net.net Q x true ((a+1)/2) ((b+1)/2) ((c+1)/2) ≤ 0 :=
    nonpos_of_mul_nonpos_right ((go hgm bgm hd.2).trans gm) hj
  have f := hnet.good _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) g
  have hn : 0 ≤ rv a b c RP := (mul_nonneg (Nat.cast_nonneg K) f).trans (go hres bRP' hs.2)
  rw [hRP,map_sub,map_lamV2,he,hρu,hρv,hρt] at hn
  simp only [map_sub,map_natCast] at hn
  exact sub_nonneg.mp hn

/-- info: 'N16.Separation.Star3.ty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ty
end N16.Separation.Star3
