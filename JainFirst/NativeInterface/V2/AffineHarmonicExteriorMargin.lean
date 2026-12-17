module

public import JainFirst.NativeInterface.V2.AffineHarmonicExternalClearance
import all JainFirst.NativeInterface.V2.AffineHarmonicExternalClearance
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.RelativeRescaling

/-! The actual centered harmonic cut has a quantitative exterior buffer.
Enlarging its single radius gives strict room for a smooth cutoff. -/

open Complex Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace MarkedAffineSplice

private def harmonicEnlargeInput {n : ℕ} (d : Domain n) (hn : 2 ≤ n) (i : Fin n)
    (c : ℝ) (hc : c ∈ Ico 1 3) : AffineEndRadii d (by omega) where
  input a := if a = i then c * (harmonicAffineEndRadii d hn).input a
    else (harmonicAffineEndRadii d hn).input a
  input_pos a := by
    split
    · exact mul_pos (zero_lt_one.trans_le hc.1) ((harmonicAffineEndRadii d hn).input_pos a)
    · exact (harmonicAffineEndRadii d hn).input_pos a
  input_separated a b hab := by
    let R := harmonicAffineEndRadii d hn
    let g := ‖(finiteCoordinate d a : ℂ) - (finiteCoordinate d b : ℂ)‖
    have hA : 8 * R.input a ≤ g := harmonicAffineEndRadii_input_le_gap d hn hab
    have hB : 8 * R.input b ≤ g := by
      simpa only [g,norm_sub_rev (finiteCoordinate d b : ℂ) (finiteCoordinate d a : ℂ)] using
        harmonicAffineEndRadii_input_le_gap d hn hab.symm
    have hg : 0 < g := (mul_pos (by norm_num : (0 : ℝ) < 8) (R.input_pos a)).trans_le hA
    have hca := mul_le_mul_of_nonneg_left hA (zero_lt_one.trans_le hc.1).le
    have hcb := mul_le_mul_of_nonneg_left hB (zero_lt_one.trans_le hc.1).le
    have hcg := mul_lt_mul_of_pos_right hc.2 hg
    change 2 * (if a = i then c * R.input a else R.input a) +
      2 * (if b = i then c * R.input b else R.input b) < g
    by_cases ha : a = i
    · have hb : b ≠ i := fun he ↦ hab (ha.trans he.symm)
      rw [ite_eq_left ha,ite_eq_right hb]
      linarith only [hca,hB,hcg]
    · by_cases hb : b = i
      · rw [ite_eq_right ha,ite_eq_left hb]
        linarith only [hA,hcb,hcg]
      · rw [ite_eq_right ha,ite_eq_right hb]
        exact R.input_separated a b hab
  output := (harmonicAffineEndRadii d hn).output
  output_wide a := by
    let hpos : 1 ≤ n := by omega
    let R := harmonicAffineEndRadii d hn
    let W := inputWidth d hpos
    have hW : 0 < W := DomainTree.inputWidth_pos_of_stable d hn hpos
    have hLow : finiteCoordinate d (first hpos) ≤ finiteCoordinate d a :=
      (coordinate_strictMono d).monotone (Nat.zero_le _)
    have hHigh : finiteCoordinate d a ≤ finiteCoordinate d (last hpos) := by
      apply (coordinate_strictMono d).monotone
      have ha := a.isLt
      change a.val ≤ n - 1
      omega
    have hAbs : ‖(finiteCoordinate d a : ℂ) - (affineOutputAnchor d hpos : ℂ)‖ ≤ W := by
      change ‖(finiteCoordinate d a : ℂ) - (finiteCoordinate d (first hpos) : ℂ)‖ ≤
        finiteCoordinate d (last hpos) - finiteCoordinate d (first hpos)
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hLow)]
      exact sub_le_sub_right hHigh _
    have hR : R.input a ≤ W / 8 := harmonicInputRadius_le_eighth_width d hn a
    have hMul := mul_le_mul_of_nonneg_right hc.2.le (R.input_pos a).le
    change ‖(finiteCoordinate d a : ℂ) - (affineOutputAnchor d hpos : ℂ)‖ +
      2 * (if a = i then c * R.input a else R.input a) < R.output
    rw [show R.output = 2 * W from harmonicAffineEndRadii_output _ _]
    split <;> linarith only [hAbs,hR,hW,hMul]

end MarkedAffineSplice

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (c : ℝ) (hc : c ∈ Ico 1 3)

local notation "H" => (fun v ↦ harmonicAffineEndRadii (T.domain v) (And.left hT v))

private def harmonicEnlargeOuter (e : Fin T.edges) : T.AffineTreeEndRadii hT :=
  fun v ↦ if hv : v = T.parent e then
    harmonicEnlargeInput (T.domain v) (hT.1 v) (Fin.cast (congrArg T.arity hv.symm) (T.slot e)) c hc
  else H v

private theorem harmonicEnlargeOuter_output (e : Fin T.edges) (v : Fin (T.edges+1)) :
    (T.harmonicEnlargeOuter hT c hc e v).output = (H v).output := by
  unfold harmonicEnlargeOuter
  split <;> rfl

private theorem harmonicEnlargeOuter_input_le (e : Fin T.edges)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    (H v).input i ≤ (T.harmonicEnlargeOuter hT c hc e v).input i := by
  unfold harmonicEnlargeOuter
  split
  · dsimp only [harmonicEnlargeInput]
    split
    · exact le_mul_of_one_le_left ((H v).input_pos i).le hc.1
    · exact le_rfl
  · exact le_rfl

private theorem harmonicEnlargeOuter_at (e : Fin T.edges) :
    T.affineEdgeOuterRadius hT (T.harmonicEnlargeOuter hT c hc e) e =
      c * T.affineEdgeOuterRadius hT H e := by
  unfold affineEdgeOuterRadius harmonicEnlargeOuter
  rw [dite_eq_left rfl]
  unfold harmonicEnlargeInput
  simp

variable {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun f ↦ le_of_lt (hp f))
local notation "A" => T.affineContract hT p hn

include hc in
set_option maxHeartbeats 1800000 in
/-- Every exterior external mark stays at least a factor c from the
actual harmonic upper cut, for all 1 ≤ c < 3. -/
theorem affineHarmonic_externalMark_ge_factor_outer
    (hBound : ∀ f, T.edgeDilation hT p.1 f * (H f.succ).output < T.affineEdgeOuterRadius hT H f)
    (e : Fin T.edges) (x : T.KeptInput {f | p.1 f = 0})
    (hApart : ¬ Nonempty (T.DownPath e.succ x.val.1)) :
    c * T.affineEdgeOuterRadius hT H e ≤
      T.affineCenteredNodeDistance hT p hn e
        (((A).gauge x.val.1).toFun ((T.domain x.val.1).puncture x.val.2.succ)) := by
  let R := T.harmonicEnlargeOuter hT c hc e
  let z := (T.domain x.val.1).puncture x.val.2.succ
  let y := ((A).gauge x.val.1).toFun z
  have hB (f : Fin T.edges) :
      T.edgeDilation hT p.1 f * (R f.succ).output < T.affineEdgeOuterRadius hT R f := by
    rw [T.harmonicEnlargeOuter_output hT c hc e f.succ]
    exact (hBound f).trans_le (T.harmonicEnlargeOuter_input_le hT c hc e (T.parent f) (T.slot f))
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain x.val.1).puncture_mem_discBoundary x.val.2.succ)
  have hz0 : z ≠ (T.domain x.val.1).puncture 0 := fun he ↦ Fin.succ_ne_zero _
    (polygonDomain_puncture_injective _ he)
  have hCap : ‖outputHalfPlaneCoordinate (T.domain x.val.1) z - (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)‖ ≤
      (R x.val.1).input x.val.2 := by
    rw [show outputHalfPlaneCoordinate (T.domain x.val.1) z = (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)
      from finitePuncture_coordinate _ _,sub_self,norm_zero]
    exact ((R x.val.1).input_pos x.val.2).le
  have hY : y ∈ T.ownBeforePunctures hT R p hp x.val.1 :=
    T.ownBeforePunctures_at_input hT R p hp x hz hz0 hCap
  have hOut := T.outer_not_mem_of_unrelated_owner
    (T.outerBeforePunctures hT R p hp) (T.innerBeforePunctures hT R p hp) hT
    (T.inner_subset_outer_before hT R p hp hB) (T.nested_before hT R p hp)
    (T.siblings_disjoint_before hT R p hp) hY.2.1 hY.2.2 hApart
  apply le_of_not_gt
  intro hlt
  apply hOut
  refine ⟨hY.1,?_⟩
  rwa [T.harmonicEnlargeOuter_at hT c hc e]

end DomainTree

end JainFirst.NativeInterface.V2
