module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceConsumers

/-! The exact consumer on the common finite-carrier ray is the original
pairwise equation/phase/correction consumer restricted to that ray, not
a second gauge. In particular its source maps are still the ones chosen
before any slice inverse or Newton zero. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance consumerRayFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (hW : NeckContinuousFrames W)
  {N : ℝ} (hN : W.frames.start ≤ N) (a : Ici N)

local notation "i" => neckRayInclusion G φ W hN
local notation "A" => retainedTwistedSourceGauge G φ W hW (i a)
local notation "A'" => restrictedTwistedSourceGauge G φ W hW hN a
local notation "Xe" => StripW1p δ (twistedPlanes W (i a)) 4

/-- Include a point of the smaller gauge neighborhood into the very same
original-ray neighborhood, preserving its actual neck length. -/
def originalGaugePoint (R : (A').neighborhood) : (A).neighborhood :=
  ⟨i R.val, R.property⟩

/-- The equation-side source map at a common-ray point is literally the
weighted gauge of that ray followed by the chosen constant twist. -/
theorem intoLiteral_on_commonRay (R : (A').neighborhood) :
    intoLiteral W (i a) A (originalGaugePoint G φ W hW hN a R) =
      (((A').gauge R).sourceEquiv δ hw.1.le 4).trans
        (literalSourceTwist W (i R.val)) := rfl

/-- The source map above is the same one as the glued-manifold/collar
literal source identification after the base twist. -/
theorem intoLiteral_on_commonRay_apply (R : (A').neighborhood) (x : Xe) :
    intoLiteral W (i a) A (originalGaugePoint G φ W hW hN a R) x =
      restrictedLiteralSourceGauge G φ W hW hN a R (literalSourceTwist W (i a) x) := by
  rw [intoLiteral_on_commonRay]
  simp only [restrictedLiteralSourceGauge, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.intoLiteral_on_commonRay_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.intoLiteral_on_commonRay_apply
