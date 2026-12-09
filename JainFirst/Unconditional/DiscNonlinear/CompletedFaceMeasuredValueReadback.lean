module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalMeasuredJets
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation

/-! The actual continuous spatial value representative of the same
retained Q has exactly the measured value slot with the original
exponential end weight removed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε

theorem readValue_ae_measured_value_slot (b : X) :
    Q.readValue b =ᵐ[μa] fun z ↦ Real.exp (-δ * |z.1|) • (Q.measuredJets b z).1 := by
  have hAC : μa ≪ ν := withDensity_absolutelyContinuous _ _
  have hR := (Q.native.tube.fullBoundedValue_ae (Q.sourceEquiv.symm b)).filter_mono hAC.ae_le
  have hJ := faceConformalMeasuredJetReadback_ae side node Q.scale_pos δ Q.native.chart.planes
    (Q.sourceEquiv.symm b)
  change (Q.measuredJets (Q.sourceEquiv (Q.sourceEquiv.symm b)) : Point → E × E × E) =ᵐ[μa] _ at hJ
  rw [Q.sourceEquiv.apply_symm_apply] at hJ
  filter_upwards [hR,hJ] with z hz hz'
  have hslot : (Q.measuredJets b z).1 = (((Q.sourceEquiv.symm b).val) z).1 := by
    rw [hz']
  change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z = _
  rw [hslot]
  exact hz

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.readValue_ae_measured_value_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.readValue_ae_measured_value_slot
