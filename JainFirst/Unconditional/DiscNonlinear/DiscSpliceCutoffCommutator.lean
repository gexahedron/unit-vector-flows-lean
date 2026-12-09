module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffMeasured
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffGeometry
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredActualCentreDerivative
import Mathlib.Tactic.Abel

/-! The zero-order term cancels for the derivative of the exact retained
row, not for a substitute operator. In its prescribed conformal measure
only the two first-order transition terms remain. The fixed physical
cutoff gives support and a pointwise bound, not a vanishing splice error. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "a" => faceSourceFactor side node ε

/-- Consume any exact slot readback of this same realized derivative. This
separates the scalar Leibniz identity from how a particular original
ordinary or local-S row proves its physical coefficient realization. -/
theorem derivative_cutoff_commutator_of_ae_slots
    (J₀ S₀ : Point → E →L[ℝ] E)
    (hSlots : ∀ b : X, (Q.derivative b : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 + J₀ z (((Q.measuredJets b) z).2.2) +
        S₀ z (((Q.measuredJets b) z).1))
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) (b : X) :
    (fun z ↦ Q.derivative (Q.measuredCutoffSource χ hχ hC b) z -
      χ z • Q.derivative b z) =ᵐ[μa] fun z ↦
        (a z * fderiv ℝ χ z (1,0)) • ((Q.measuredJets b) z).1 +
          (a z * fderiv ℝ χ z (0,1)) • J₀ z (((Q.measuredJets b) z).1) := by
  filter_upwards [hSlots b,hSlots (Q.measuredCutoffSource χ hχ hC b),
    Q.measuredCutoffSource_ae χ hχ hC b] with z hDbz hDcz hz
  rw [hDcz,hDbz,hz]
  simp only [map_add,map_smul,smul_add]
  abel

variable {Z : Type} [ProperSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Q.native.tube.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Q.native.tube.radius))
    (hBg : bg ∈ boundedCompositionDomain U)
    (hCoe : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) Q.native.tube.radius,
      G (bg z,v) = Q.native.tube.pairPrincipalInFrame A z v ∧
      F (bg z,v) = Q.native.tube.pairZerothResidualInFrame A z v)

include hU F hG hF hBg hCoe

theorem derivative_cutoff_commutator_ae (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) (b : X) :
    (fun z ↦ Q.derivative (Q.measuredCutoffSource χ hχ hC b) z -
      χ z • Q.derivative b z) =ᵐ[μa] fun z ↦
        (a z * fderiv ℝ χ z (1,0)) • ((Q.measuredJets b) z).1 +
          (a z * fderiv ℝ χ z (0,1)) • G (bg z,0) (((Q.measuredJets b) z).1) := by
  let S₀ : Point → E →L[ℝ] E := fun z ↦ a z • fderiv ℝ (fun v : E ↦ F (bg z,v)) 0
  have hSlots (v : X) : (Q.derivative v : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets v) z).2.1 + G (bg z,0) (((Q.measuredJets v) z).2.2) +
        S₀ z (((Q.measuredJets v) z).1) := by
    simpa only [S₀,smul_apply] using
      Q.derivative_ae_actual_scaled_slots bg U hU G F hG hF hBg hCoe v
  exact Q.derivative_cutoff_commutator_of_ae_slots (fun z ↦ G (bg z,0)) S₀ hSlots χ hχ hC b

/-- Apply the exact commutator to the cutoff already used to define the
preglue, on the same face and node. It vanishes off that true annulus. -/
theorem derivative_physicalCutoff_eq_off_transition {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖DiscSpliceCutoff.physicalCutoff side node z‖ +
      ‖fderiv ℝ (DiscSpliceCutoff.physicalCutoff side node) z‖ ≤ C) (b : X) :
    ∀ᵐ z ∂μa, z ∉ DiscSpliceCutoff.physicalTransition side node →
      Q.derivative (Q.measuredCutoffSource (DiscSpliceCutoff.physicalCutoff side node)
        (DiscSpliceCutoff.physicalCutoff_contDiff side node) hC b) z =
        DiscSpliceCutoff.physicalCutoff side node z • Q.derivative b z := by
  filter_upwards [Q.derivative_cutoff_commutator_ae bg U hU G F hG hF hBg hCoe
    (DiscSpliceCutoff.physicalCutoff side node) (DiscSpliceCutoff.physicalCutoff_contDiff side node)
    hC b] with z hz hNot
  rw [DiscSpliceCutoff.physicalCutoff_fderiv_zero side node hNot] at hz
  exact sub_eq_zero.mp (by simpa using hz)

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_cutoff_commutator_of_ae_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_cutoff_commutator_of_ae_slots

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_cutoff_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_cutoff_commutator_ae

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_physicalCutoff_eq_off_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_physicalCutoff_eq_off_transition
