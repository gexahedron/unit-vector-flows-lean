module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros

/-!
# Identity-face application at the selected compact charts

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
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactBoundaryStateNormedSpace (index : Type) [Fintype index]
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


/-- The identity equation has the same physical solutions and full chord
paths as the original autonomous strip equation. -/
theorem identity_base_strip {A : StripData Form}
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    {D : ContinuationData Form} (hD : D = ContinuationData.ofStripData A)
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) :
    ∃ v : Strip A input output, u.map = v.map := by
  subst D
  exact ⟨identityToStrip u, rfl⟩

/-- Apply the selected base regularity to the state block of this very
joint chart, with the original relative parameter at neck zero. -/
theorem OriginalCompactLocalZerosAt.identity_state
    {low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
    {A B : StripData (sphereProductForm (Dart Edge))}
    {Qf : CompactContinuationFamily (E := Edge) A B}
    {Qr : CompactContinuationFamily (E := Edge) B A}
    {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters} {δ : ℝ}
    {L₀ L₁ : Set (Dart Edge → UnitSphere)} {input output : HamiltonianChord A L₀ L₁}
    (a : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    (h : OriginalCompactLocalZerosAt low high Qf Qr bf br p₀ δ L₀ L₁ a.map input.val output.val)
    (hT : p₀.1 = 0) (hδ : 0 < δ)
    (hL₀ : low.support = L₀) (hL₁ : high.support = L₁)
    (hBase : ∀ v : Strip A input output, ActualStripStateRegular low high δ v) :
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = a.map ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    P.linearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).index = P.linearization.index + 1 ∧
    CompactJointZeroChart P L₀ L₁ a.map ∧
    Surjective (fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0) := by
  obtain ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart⟩ := h
  refine ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart,?_⟩
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [cobordismFixedBoundary_embeddingBrane, h₀]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [cobordismFixedBoundary_embeddingBrane, h₁]
  obtain ⟨v,hv⟩ := identity_base_strip (input := input) (output := output)
    (by rw [hT, selectedCompactRelativeData_identity]) a
  obtain ⟨H⟩ := hGeom
  exact P.identity_state_surjective H hT hδ low high hL₀ hL₁ hj₀ hj₁
    v (hu.trans hv) (hBase v) hFred

end Compact
end JainFirst.Unconditional.RelativeContinuationFredholm
