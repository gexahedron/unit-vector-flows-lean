module

public import JainFirst.Pairwise.TrineHeightGluingInverse
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseZero
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! A recovered original trine strip solves the literal retained offset
equation. The offset is the original centre residual, not assumed zero. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : NormedAddCommGroup TrineSpatialFeatures := inferInstance
local instance : NormedSpace ℝ TrineSpatialFeatures := inferInstance
local instance : NormedAddCommGroup TrineSpatialJetFeatures := inferInstance
local instance : NormedSpace ℝ TrineSpatialJetFeatures := inferInstance
local instance : NormedAddCommGroup TrineGluingMiddleJetFeatures := inferInstance
local instance : NormedSpace ℝ TrineGluingMiddleJetFeatures := inferInstance
local instance : NormedAddCommGroup TrineGluingWholeFeatures := inferInstance
local instance : NormedSpace ℝ TrineGluingWholeFeatures := inferInstance

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius ℓ
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- Reverse readout of the offset section at the exact recovered original
physical solution. The proof uses all three literal completed jet slots. -/
theorem trine_retainedOffset_eq_zero_of_actual_strip
    {ℓ : ℝ} (Z : Packet ℓ) (hδ : 0 ≤ δ)
    (e : StripLp (E := Fibre) 4)
    (he : (e : Point → Fibre) =ᵐ[μ]
      (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0)))
    (w : Strip D input output)
    {x : StripW1p δ
      (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
        L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4}
    (hx : x ∈ Z.tube.region) (hMap : Z.tube.map x = w.map)
    (hξ : ContDiffOn ℝ ∞ (Z.tube.fullBoundedValue x : Point → Fibre) Floer.closedStrip) :
    Z.tube.spatialOffsetSection (background ℓ) I.whole_data.domain I.whole_data.domain_isOpen
      G F Z.principal_smooth Z.residual_smooth e x = 0 := by
  exact retainedEquation_eq_zero_of_actualStrip (A := D) (δ := δ) Z.tube
    (Z.tube.spatialOffsetSection (background ℓ) I.whole_data.domain I.whole_data.domain_isOpen
      G F Z.principal_smooth Z.residual_smooth e)
    (fun z x ↦ G (background ℓ z,x)) (fun z x ↦ F (background ℓ z,x))
    (fun y hy ↦ Z.tube.spatialOffsetSection_ae (background ℓ)
      I.whole_data.domain I.whole_data.domain_isOpen G F Z.principal_smooth Z.residual_smooth e
        he Z.background_mem y hy)
    Z.coefficients_exact hδ w x hx hMap hξ

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trine_retainedOffset_eq_zero_of_actual_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trine_retainedOffset_eq_zero_of_actual_strip
