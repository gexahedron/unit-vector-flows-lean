module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalSource
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalTarget

/-!
# One measured representation of the same retained native disc section

The source uses the actual slotwise completed `W¹,⁴` for the smooth
positive conformal factor of the original face. The target uses its literal
conformal `L⁴` volume. No new datum, end weight, tube, map, disc, or point
is chosen. This transport is asserted for a fixed positive scale only.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 55000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}

variable (A : StripData form) (x : HamiltonianChord A L₀ L₁)
  (lower upper : BraneData I M) (centre : C(Sq, M)) (δ : ℝ)

/-- The exact same native witness together with the explicit choice of
measured source/target coordinates at its fixed scale. -/
structure ConformalRetainedDiscSection (side : Bool) (node ε : ℝ) where
  native : RetainedNativeDiscSection A x lower upper centre δ
  scale_pos : 0 < ε

variable {A x lower upper centre δ} {side : Bool} {node ε : ℝ}

namespace RetainedNativeDiscSection

/-- Transport the supplied exact chart; do not choose a new section. -/
def withConformalMeasure (W : RetainedNativeDiscSection A x lower upper centre δ)
    (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ConformalRetainedDiscSection A x lower upper centre δ side node ε :=
  ⟨W, hε⟩

end RetainedNativeDiscSection

namespace ConformalRetainedDiscSection

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "Xε" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "Y₀" => StripLp (E := E) 4
local notation "Yε" => Lp E 4 (faceConformalMeasure side node ε)

def sourceEquiv : X₀ ≃L[ℝ] Xε :=
  faceConformalSourceEquiv side node Q.scale_pos δ Q.native.chart.planes

def targetEquiv : Y₀ ≃L[ℝ] Yε :=
  faceMeasuredResidualEquiv side node Q.scale_pos

/-- The actual measured source jets. The flat encoding used by Xε is
isometric to these literal slots in the prescribed conformal measure. -/
def measuredJets (b : Xε) : Lp (E × E × E) 4 (faceConformalMeasure side node ε) :=
  (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm b.val

theorem measuredJets_norm (b : Xε) : ‖Q.measuredJets b‖ = ‖b‖ :=
  (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm.norm_map b.val

def region : Set Xε := Q.sourceEquiv.symm ⁻¹' Q.native.chart.region

def core : Set Xε := Q.sourceEquiv.symm ⁻¹' Q.native.chart.core

def map (b : Xε) : C(Sq, M) :=
  Q.native.chart.map (Q.sourceEquiv.symm b)

def frame (b : Xε) (z : Point) :
    TangentSpace I (stripMap (Q.map b) z) ≃L[ℝ] E :=
  Q.native.chart.frame (Q.sourceEquiv.symm b) z

def physicalValue : Xε →L[ℝ] C₀(ClosedStripDomain, E) :=
  Q.native.tube.value.comp Q.sourceEquiv.symm.toContinuousLinearMap

def readValue (b : Xε) (z : Point) : E :=
  Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z

theorem readValue_eq (b : Xε) (z : Point) :
    Q.readValue b z = Q.physicalValue b (closedStripValuePoint z) :=
  Q.native.tube.fullBoundedValue_apply (Q.sourceEquiv.symm b) z

def equation (b : Xε) : Yε :=
  Q.targetEquiv (Q.native.chart.sectionMap (Q.sourceEquiv.symm b))

def derivative : Xε →L[ℝ] Yε :=
  Q.targetEquiv.toContinuousLinearMap.comp
    (Q.native.linearization.comp Q.sourceEquiv.symm.toContinuousLinearMap)

theorem zero_mem_core : 0 ∈ Q.core := by
  change Q.sourceEquiv.symm 0 ∈ Q.native.chart.core
  simpa only [map_zero] using Q.native.zero_core

theorem map_centre : Q.map 0 = centre := by
  simpa only [map, map_zero] using Q.native.centre_eq

theorem map_ends (b : Xε) (t : ChordInterval) :
    Q.map b (chordStart, t) = x.val t ∧ Q.map b (chordFinish, t) = x.val t :=
  Q.native.ends (Q.sourceEquiv.symm b) t

theorem map_original_boundary {b : Xε} (hb : b ∈ Q.region)
    (edge : Bool) (s : ℝ) :
    stripMap (Q.map b) (s, if edge then 1 else 0) ∈
      (if edge then upper else lower).support :=
  Q.native.original_boundary (Q.sourceEquiv.symm b) hb edge s

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.measuredJets_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measuredJets_norm

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.map_original_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_original_boundary

end ConformalRetainedDiscSection
end JainFirst.Unconditional.DiscNonlinear
