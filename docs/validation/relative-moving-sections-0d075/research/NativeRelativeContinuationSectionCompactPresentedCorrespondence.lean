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

section OriginalPresentations

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance compactCorrespondenceVertexBoundaryless :
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactCorrespondenceVertexManifold :
    IsManifold (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model ∞
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
local instance compactCorrespondenceStageBoundaryless (s : Finset E) :
    (nativeStageBrane s).model.Boundaryless :=
  inferInstanceAs (nativeStageModel s).Boundaryless
local instance compactCorrespondenceStageManifold (s : Finset E) :
    IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))

/-- The original ordinary physical certificates supply both directions in one compact chart. -/
theorem exists_ordinary_compactPresentedCorrespondence
    {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (Aord : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ Aord δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Aord.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (Aord.data s))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : mixedStageChord G (Aord.data s) s}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input.val output.val) :
    CompactPresentedCorrespondence
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedRecovery_with_nativeCoverage
    (exists_ordinary_compactPresentedRecovery G φ Aord s hOrd Qf Qr bf br p₀ u)
    (fun q v ↦ compactRelative_ordinary_fullEndJets G φ Aord s hOrd Qf Qr bf br q.1 q.2 v)

local instance compactCorrespondenceFinalVertexBoundaryless
    (A : StripData (sphereProductForm (Dart E))) :
    (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactCorrespondenceFinalVertexManifold
    (A : StripData (sphereProductForm (Dart E))) :
    IsManifold
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model ∞
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))

/-- The original ordinary final-time certificates supply both directions in one compact chart. -/
theorem exists_ordinaryFinal_compactPresentedCorrespondence
    {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (Aord : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ Aord δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E)
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E))) B)
    (Qr : CompactContinuationFamily (E := E) B
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E))))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : HamiltonianChord
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E)))
      (chordFinalLower (Aord.data s) G.vertexConstraint) (edgeStage s)}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ chordFinalLower (Aord.data s) G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val) :
    CompactPresentedCorrespondence
      (chordFinalLowerBrane (Aord.data s)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageBrane s)
      (ContinuationWeight.chordFlowForward_lagrangianEmbedding (Aord.data s)
        (sphereProductForm_isSymplectic (Dart E))
        (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedRecovery_with_nativeCoverage
    (exists_ordinaryFinal_compactPresentedRecovery G φ Aord s hOrd Qf Qr bf br p₀ u)
    (fun q v ↦ compactRelative_ordinaryFinal_fullEndJets G φ Aord s hOrd Qf Qr bf br q.1 q.2 v)

omit [Fintype V] in
local instance compactCorrespondenceTraceBoundaryless
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    (nativeTraceEndStageBrane hR hsmall edge i).model.Boundaryless :=
  inferInstanceAs (nativeStageModel i.1).Boundaryless

omit [Fintype V] in
local instance compactCorrespondenceTraceManifold
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    IsManifold (nativeTraceEndStageBrane hR hsmall edge i).model ∞
      (nativeTraceEndStageBrane hR hsmall edge i).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))

/-- The original cylindrical physical certificates supply both directions in one compact chart. -/
theorem exists_cylindricalPhysical_compactPresentedCorrespondence
    (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : Dart E → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (originalHeightData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalHeightData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a_cyl i) i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    CompactPresentedCorrespondence
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR
        (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedRecovery_with_nativeCoverage
    (exists_cylindricalPhysical_compactPresentedRecovery G φ edge hRef upper hUpper hR a_cyl i hCyl Qf Qr bf br p₀ u)
    (fun q v ↦ compactRelative_cylindricalPhysical_fullEndJets G φ edge hRef upper hUpper
      hR a_cyl i hCyl Qf Qr bf br q.1 q.2 v)

/-- The original cylindrical final-time certificates supply both directions in one compact chart. -/
theorem exists_cylindricalFinal_compactPresentedCorrespondence
    (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : Dart E → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (originalFinalData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalFinalData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i)
      (chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    CompactPresentedCorrespondence
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a_cyl i)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (ContinuationWeight.chordFlowForward_lagrangianEmbedding
        (originalHeightData hRef upper hUpper a_cyl i)
        (sphereProductForm_isSymplectic (Dart E))
        (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
      (nativeTraceEndStageParam_isLagrangianEmbedding hR
        (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedRecovery_with_nativeCoverage
    (exists_cylindricalFinal_compactPresentedRecovery G φ edge hRef upper hUpper hR a_cyl i hCyl Qf Qr bf br p₀ u)
    (fun q v ↦ compactRelative_cylindricalFinal_fullEndJets G φ edge hRef upper hUpper
      hR a_cyl i hCyl Qf Qr bf br q.1 q.2 v)

end OriginalPresentations
end JainFirst.Pairwise.NativeRelativeContinuationSection
