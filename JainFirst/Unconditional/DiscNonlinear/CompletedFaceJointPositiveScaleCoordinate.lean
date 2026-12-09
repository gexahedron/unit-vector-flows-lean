module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
import all JainFirst.Native.NativeDiscFacePreglueCutoff
import all JainFirst.Native.NativeDiscFacePreglueDomain

/-! The original cutoff insertion is jointly smooth in the positive scale
and the closed strip coordinates. -/

@[expose] public noncomputable section

open Complex Set
open scoped ContDiff

namespace JainFirst.NativeDiscFacePreglue

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The actual positive-scale/closed-strip product, including both physical edges. -/
abbrev positiveScaleClosedStrip : Set (ℝ × (ℝ × ℝ)) :=
  Ioi (0 : ℝ) ×ˢ closedStrip

theorem contDiffOn_jointPositiveScale_discCoordinate (upper : Bool) (node : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ discCoordinate upper node p.1 p.2)
      positiveScaleClosedStrip := by
  let z (p : ℝ × (ℝ × ℝ)) : ℂ := sideCoordinate upper node p.2
  have hz : ContDiff ℝ ∞ z := (sideCoordinate_contDiff upper node).comp contDiff_snd
  have hβ : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.1 * insertionCutoff (z p)) :=
    contDiff_fst.mul (insertionCutoff_contDiff.comp hz)
  have hI : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
      Complex.I * ((p.1 * insertionCutoff (z p) : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hβ)
  have hn := hz.sub hI
  have hd := hz.add hI
  have hden (p : ℝ × (ℝ × ℝ)) (hp : p ∈ positiveScaleClosedStrip) :
      z p + Complex.I * ((p.1 * insertionCutoff (z p) : ℝ) : ℂ) ≠ 0 :=
    cutoffCayley_denominator_ne_zero insertionCutoff insertionCutoff_nonneg
      insertionCutoff_pos_zero hp.1 (sideCoordinate_mem_halfPlane upper node hp.2)
  have hN := hn.contDiffOn (s := positiveScaleClosedStrip)
  have hD := hd.contDiffOn (s := positiveScaleClosedStrip)
  have hp := hN.mul (hD.inv hden)
  simpa only [discCoordinate, cutoffCayley, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, z] using hp

end JainFirst.NativeDiscFacePreglue

/-- info: 'JainFirst.NativeDiscFacePreglue.contDiffOn_jointPositiveScale_discCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeDiscFacePreglue.contDiffOn_jointPositiveScale_discCoordinate
