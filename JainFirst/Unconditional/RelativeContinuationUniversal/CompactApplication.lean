module

public import JainFirst.Unconditional.RelativeContinuationUniversal.CompactActual
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros

/-!
# Positive-neck application at the selected compact charts

The two auxiliary sphere bases and the ordinary torus use the same local
conclusion. Opening it once retains the supplied chart, section, selected
members, whole chords, weight and both Fredholm operators.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactPositiveStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × HilbertParameters


/-- Every original local zero chart obtained for a positive neck can be
used together with universal surjectivity of its own section. -/
theorem OriginalCompactLocalZerosAt.positive_joint
    {low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
    {A B : StripData (sphereProductForm (Dart Edge))}
    {Qf : CompactContinuationFamily (E := Edge) A B}
    {Qr : CompactContinuationFamily (E := Edge) B A}
    {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters} {δ : ℝ}
    {L₀ L₁ : Set (Dart Edge → UnitSphere)} {u : C(Square, Dart Edge → UnitSphere)}
    {input output : C(ChordInterval, Dart Edge → UnitSphere)}
    (h : OriginalCompactLocalZerosAt low high Qf Qr bf br p₀ δ L₀ L₁ u input output)
    (hT : 0 < p₀.1) :
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = u ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    P.linearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).index = P.linearization.index + 1 ∧
    CompactJointZeroChart P L₀ L₁ u ∧
    Surjective (fderiv ℝ P.sectionMap (0,p₀)) := by
  obtain ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart⟩ := h
  exact ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart,
    P.compact_joint_surjective hT hFred⟩

end Compact
end JainFirst.Unconditional.RelativeContinuationFredholm
