module

public import JainFirst.Pairwise.NativeTrineRegionalZeroData
public import JainFirst.Pairwise.TrineHeightGluingNonlinearNewton
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole

/-!
# Regional zero construction for an arbitrary bounded slice inverse

One genuine nonlinear source radius is chosen before the neck, physical tube,
right inverse and residual. An exact supplied inverse bounded by any M ≥ 0
then produces a zero of the unchanged restored equation in its own range.
The original tube, nonzero offset and completed state are returned literally
through the regional-zero interface. No comparison with I.inverse_bound is
required, so a later two-phase inverse can use its own quantitative bound.
This is a pointwise Newton construction, not a coherent-family selection.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Target" => StripLp (E := Fibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius
local notation "Source" => (fun ℓ : ℝ ↦ StripW1p δ
  (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
    L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4)
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- A separately supplied exact inverse with any nonnegative uniform bound
constructs the original regional zero, in that inverse's range, with its
actual Newton bound and uniqueness. The geometric family is unchanged. -/
theorem TrineHeightGluingInverseFamily.exists_regionalZero_newton_radius
    (hδ : 0 ≤ δ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ρ > (0 : ℝ), ∀ (ℓ : ℝ) (Z : Packet ℓ) (Q : Target →L[ℝ] Source ℓ),
      (Z.tube.spatialLinearization (background ℓ)
        I.whole_data.domain I.whole_data.domain_isOpen G F
        Z.principal_smooth Z.residual_smooth).comp Q = ContinuousLinearMap.id ℝ Target →
      ‖Q‖ ≤ M → ∀ e : Target,
      (e : Point → Fibre) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0)) →
      M * ‖e‖ ≤ ρ / 2 →
      ∃ C : TrineRegionalZeroData L R ψ B I ℓ,
        C.tube_data = Z ∧ C.offset = e ∧
        C.physicalMap = Z.tube.map C.correction ∧
        C.correction ∈ closedBall (0 : Source ℓ) ρ ∧
        C.correction ∈ Q.range ∧ ‖C.correction‖ ≤ 2 * M * ‖e‖ ∧
        ∀ y ∈ closedBall (0 : Source ℓ) ρ, y ∈ Q.range →
          Z.tube.spatialOffsetSection (background ℓ)
            I.whole_data.domain I.whole_data.domain_isOpen G F
            Z.principal_smooth Z.residual_smooth e y = 0 → y = C.correction := by
  obtain ⟨ρ, hρ, hNewton⟩ := exists_trineGluing_nativeNewton_radius
    L.component R.component ψ B I.left_alignment I.right_alignment I.middle_data
    I.whole_data I.radius I.neighbourhood I.chart_radius hδ I.radius_pos M hM
  refine ⟨ρ, hρ, fun ℓ Z Q hQ hNorm e he hSize ↦ ?_⟩
  obtain ⟨x, hx, hRegion, hRange, hZero, hEstimate, hUnique, _hWeak⟩ :=
    hNewton ℓ Z Q hQ hNorm e he hSize
  let C : TrineRegionalZeroData L R ψ B I ℓ :=
    { tube_data := Z
      offset := e
      offset_eq := he
      correction := x
      correction_region := hRegion
      equation_zero := hZero }
  exact ⟨C, rfl, rfl, rfl, hx, hRange, hEstimate, hUnique⟩

end JainFirst.Pairwise.TrineAmbient
