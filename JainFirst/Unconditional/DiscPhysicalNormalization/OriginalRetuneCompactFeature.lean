module

public import JainFirst.Unconditional.DiscPhysicalNormalization.Main
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleFeatures
import Mathlib.Tactic

/-! Independent first retune consumer of the published physical
normalization. The actual moving mask and the actual original finite
feature share the literal signed rescaled point. The endpoint feature
uses the held R.fixedLift; no inverse derivative at scale zero. -/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 NativeDiscFacePreglue NativeInterface.V2
open DiscNonlinear DiscNonlinear.TrineFace
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => Ioi (0 : ℝ)
local notation "Point" => (ℝ × ℝ)
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

/-- The exact published moving mask, in the original dimensionless
physical coordinate. The 1+a factor is not dropped before the limit. -/
theorem movingDiscCutoff_rescaledPoint_literal
    {node : ℝ} {side : Bool} (C : DiscClockCutoff side node)
    (a : Pos) (z : ℂ) :
    movingDiscCutoff C a (rescaledPoint side node a.val z) =
      C.bump (rescaledPoint side node 1 (((1+a.val : ℝ) : ℂ)*z)) := by
  change C.bump ((node,if side then 1 else 0) +
      (discClockWindowScale a)⁻¹ •
      (rescaledPoint side node a.val z-(node,if side then 1 else 0))) = _
  have ha : (a.val : ℝ) ≠ 0 := a.property.ne'
  have hb : 1+a.val ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one a.property.le).ne'
  congr 1
  apply Prod.ext <;> cases side <;>
    simp [rescaledPoint,discClockWindowScale,Complex.mul_re,Complex.mul_im] <;>
    field_simp [ha,hb] <;> ring

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)

/-- Genuine finite readout on fixed time × closed disc. This, rather
than a zero-scale strip inverse, is the limiting feature supplier. -/
def originalRetuneCompactFeature (q : ℝ × ℂ) : TrineSpatialFeatures :=
  nativeTrineFeatureReadout (x.val chordStart)
    (q.1, fun i ↦ R.fixedLift i q)

theorem contDiffOn_originalRetuneCompactFeature :
    ContDiffOn ℝ ∞ (originalRetuneCompactFeature R) K :=
  (nativeTrineFeatureReadout (x.val chordStart)).contDiff.comp_contDiffOn
    (contDiff_fst.contDiffOn.prodMk (contDiffOn_pi.2 fun i ↦ R.fixedLift_smooth i))

theorem discClockFeatures_rescaledPoint_literal
    (node ε : ℝ) (hε : 0 < ε) (z : ℂ) (hcore : ‖(ε : ℂ)*z‖ ≤ 1/8) :
    discClockFeatures R ((node,ε),rescaledPoint side node ε z) =
      originalRetuneCompactFeature R ((rescaledPoint side node ε z).2,standardCayley z) := by
  rw [discClockFeatures_eq_joint]
  change nativeTrineFeatureReadout (x.val chordStart)
    ((rescaledPoint side node ε z).2, fun i ↦ R.fixedLift i
      ((rescaledPoint side node ε z).2, discCoordinate side node ε (rescaledPoint side node ε z))) = _
  rw [discCoordinate_rescaled_core side node hε z hcore]
  rfl

end JainFirst.Unconditional.DiscPhysicalNormalization

/-- info: 'JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_rescaledPoint_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_rescaledPoint_literal
