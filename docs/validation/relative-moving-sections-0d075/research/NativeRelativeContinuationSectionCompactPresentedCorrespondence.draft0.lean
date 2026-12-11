module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Both native directions in one original compact relative chart

The richer compact C and its same-reference section packet P are inherited
from the original presented recovery construction. The coverage theorem
uses that same retained geometry and completion. Each joint compact-open
neighborhood is selected before a native candidate and its end rate.

All four original presentations discharge the all-candidate full-end-jet
input from their original certificates, at the same original positive
weight. The returned bound is on fullBoundedValue, not on the weighted
Sobolev norm. No inverse continuity, Fredholm property or atlas is inferred.

This research source is uncompiled and outside the active manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.SelectedWeight
  NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 7000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Presented

variable {Edge : Type} [Fintype Edge]

/-- The two directions use the same C, P, state, original weight, full
physical map and original endpoint paths. The open neighborhood is joint
in the full parameter and compact-open map topologies. -/
def CompactPresentedCorrespondence
    (low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      low.model low.embedding)
    (hHigh : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      high.model high.embedding)
    {A B : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {L₀ L₁ : Set (Dart Edge → UnitSphere)}
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) (δ : ℝ) : Prop :=
  low.support = L₀ ∧ high.support = L₁ ∧
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  ∃ u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val,
    u'.map = u.map ∧
      ∃ C : RetainedFixedSphereProductReadout j₀ j₁ u' δ (|p₀.1| + 2),
        ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ,
          P.reference = C.toFixedSphereProductReadout ∧
          Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
          (∀ b : StripW1p δ P.reference.planes 4, b ∈ P.reference.tube.region →
            ∀ q : ℝ × HilbertParameters, q ∈ compactNeckNeighborhood p₀.1 →
              P.sectionMap (b, q) = 0 →
                b ∈ P.reference.tube.core ∧
                  ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
                    v.map = P.reference.tube.map b) ∧
          ∀ r > (0 : ℝ),
            ∃ O : Set ((ℝ × HilbertParameters) ×
                C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)),
              IsOpen O ∧ (p₀, u.map) ∈ O ∧
              (∀ q ∈ O, q.1 ∈ compactNeckNeighborhood p₀.1) ∧
              ∀ q (v : ContinuationStrip
                (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val),
                (q, v.map) ∈ O →
                ∃ x ∈ P.reference.tube.region, x ∈ P.reference.tube.core ∧
                  ‖P.reference.tube.fullBoundedValue x‖ < r ∧
                  P.reference.tube.map x = v.map ∧ P.sectionMap (x, q) = 0

/-- Extend the already constructed recovery witness using its retained
geometry. Neither reference nor section is selected again. -/
theorem compactPresentedRecovery_with_nativeCoverage
    {low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {hLow : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      low.model low.embedding}
    {hHigh : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      high.model high.embedding}
    {A B : StripData (sphereProductForm (Dart Edge))}
    {Qf : CompactContinuationFamily (E := Edge) A B}
    {Qr : CompactContinuationFamily (E := Edge) B A}
    {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
    {L₀ L₁ : Set (Dart Edge → UnitSphere)}
    {input output : HamiltonianChord A L₀ L₁}
    {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val} {δ : ℝ}
    (hRecovery : CompactPresentedRecovery low high hLow hHigh Qf Qr bf br p₀ u δ)
    (hAllEnd : ∀ q : ℝ × HilbertParameters,
      ∀ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
        ContinuationStripFullEndJets v δ) :
    CompactPresentedCorrespondence low high hLow hHigh Qf Qr bf br p₀ u δ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  dsimp only [CompactPresentedRecovery] at hRecovery
  obtain ⟨hLowSupport, hHighSupport, u', hu, C, P, hP, ⟨H⟩, hRecover⟩ := hRecovery
  have hLowRange : range ⇑j₀ = L₀ := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using hLowSupport
  have hHighRange : range ⇑j₁ = L₁ := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using hHighSupport
  have hAllEnd' : ∀ q : ℝ × HilbertParameters,
      ∀ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input.val output.val,
        ContinuationStripFullEndJets v δ := by
    intro q v
    let w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val :=
      { map := v.map
        atOutput := v.atOutput
        atInput := v.atInput
        atLower := fun t ↦ hLowRange ▸ v.atLower t
        atUpper := fun t ↦ hHighRange ▸ v.atUpper t
        smooth := v.smooth
        equation := v.equation
        finiteEnergy := v.finiteEnergy }
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, w] using hAllEnd q w
  dsimp only [CompactPresentedCorrespondence]
  refine ⟨hLowSupport, hHighSupport, u', hu, C, P, hP, ⟨H⟩, hRecover, ?_⟩
  intro r hr
  obtain ⟨O, hOpen, hCenter, hNeck, hCoverage⟩ :=
    P.exists_joint_native_coverage H input.property.2.2.1 output.property.2.2.1
      hAllEnd' r hr
  refine ⟨O, hOpen, ?_, hNeck, ?_⟩
  · simpa only [hu] using hCenter
  · intro q v hNear
    let v' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input.val output.val :=
      { map := v.map
        atOutput := v.atOutput
        atInput := v.atInput
        atLower := fun t ↦ hLowRange.symm ▸ v.atLower t
        atUpper := fun t ↦ hHighRange.symm ▸ v.atUpper t
        smooth := v.smooth
        equation := v.equation
        finiteEnergy := v.finiteEnergy }
    obtain ⟨x, hx, hCore, hBound, hMap, hZero⟩ := hCoverage q v' hNear
    exact ⟨x, hx, hCore, hBound, hMap, hZero⟩

end Presented

end JainFirst.Pairwise.NativeRelativeContinuationSection
