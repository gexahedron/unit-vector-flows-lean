module

public import JainFirst.Unconditional.TrineCoherentCorrections.Interfaces
public import JainFirst.Pairwise.TrineSpatialGluingParameterOffset
public import JainFirst.Pairwise.TrineSpatialGluingOffsetReadout

/-!
# Every original packet carries the original offset

For every neck `ℓ` at which an original physical tube packet of the splice exists, the weighted physical
preglue residual `z ↦ e^{δ|z₁|} F(background ℓ z, 0)` is an element of the original `L⁴` target. The
residual is read through the packet's exact coefficients; it vanishes off the fixed neck window because the
centre of the tube is the literal pregluing (`trineSpatial_pairZeroth_zero_off_neck`). No threshold on `ℓ`
enters. This is the interface needed to instantiate `LocalEquationContinuity` (whose parameter
neighbourhood carries packets but no offsets).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞
local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _

/-- Every original packet at `ℓ` carries the original offset at `ℓ`. -/
theorem exists_originalOffset_of_packet {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
    {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
    (I : TrineHeightGluingInverseFamily L R ψ B) (ℓ : ℝ) (Z : Packet I ℓ) :
    ∃ e : Y, IsOriginalOffset I ℓ e := by
  have hcont : ContinuousOn (fun w : TrineGluingWholeFeatures ↦
      trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ
        I.left_alignment I.right_alignment (w, 0)) I.whole_data.domain := by
    refine Z.residual_smooth.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn ?_
    intro w hw
    exact ⟨hw, mem_ball_self Z.tube.radius_pos⟩
  let f : Point →ᵇ Fibre := boundedOpenComposition (fun w : TrineGluingWholeFeatures ↦
      trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ
        I.left_alignment I.right_alignment (w, 0)) I.whole_data.domain hcont
    (trineSpatialGluingWholeBackground L.representative R.representative L.transport
      R.transport L.component.background R.component.background ℓ)
  have hf : ∀ z, f z = trineSpatialGluingWholeResidual L.representative.map R.representative.map
      D ψ I.left_alignment I.right_alignment
      (trineSpatialGluingWholeBackground L.representative R.representative L.transport
        R.transport L.component.background R.component.background ℓ z, 0) :=
    fun z ↦ boundedOpenComposition_apply _ _ hcont Z.background_mem z
  have hSupport : ∀ z ∈ Floer.openStrip, z ∉ chordPreglueWindow → f z = 0 := by
    intro z hz hOuter
    rw [hf z, (Z.coefficients_exact z hz 0 (mem_ball_self Z.tube.radius_pos)).2]
    exact trineSpatial_pairZeroth_zero_off_neck Z.tube D L.representative R.representative ψ ℓ
      Z.map_zero hz hOuter
  refine ⟨spatialGluingParameterOffsetMap δ f, ?_⟩
  filter_upwards [spatialGluingParameterOffsetMap_ae_of_support δ f hSupport] with z hz
  rw [hz, hf z]

end JainFirst.Unconditional.TrineCoherentCorrections
