module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleCentreRepresentative
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleCentreReadback

/-! The jointly continuous original ordinary zero-state representative
reads the actual flattened measured offset on the literal compact
insertion support. No assertion of continuity in L⁴ is made here. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "D" => Dart E
local notation "Point" => ℝ × ℝ
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "side" => j.2.2.1

/-- The actual transport at the zero state, in the fixed flat strip
measure, is precisely the indicator of the original insertion support
and the same jointly defined finite-coefficient representative. -/
theorem ordinaryMeasured_centre_flatten_ae_positiveScaleRepresentative
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    ((faceConformalLpIsometry side node hε (Q.equation 0) :
      StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν]
      (discCentreInsertionSupport side node).indicator
        (fun z ↦ ordinaryPositiveScaleCentreRepresentative W j node (ε,z)) := by
  have hRead := ordinaryMeasured_centre_flatten_ae_fixed_scaledZ W j node hw hW hε
  filter_upwards [hRead] with z hz
  by_cases h : z ∈ discCentreInsertionSupport side node
  · have hzS : z ∈ Floer.closedStrip := h.1
    have hβ := jointPositiveScaleOrdinaryBackground_eq_actual W j node hw hε hzS
    rw [Set.indicator_of_mem h,ordinaryPositiveScaleCentreRepresentative,hβ]
    simpa only [Set.indicator_of_mem h] using hz
  · simpa only [Set.indicator_of_notMem h] using hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_centre_flatten_ae_positiveScaleRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_centre_flatten_ae_positiveScaleRepresentative

end JainFirst.Unconditional.DiscNonlinear
