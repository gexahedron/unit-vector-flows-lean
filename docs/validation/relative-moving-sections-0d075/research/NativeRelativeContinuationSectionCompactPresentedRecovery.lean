module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Original compact boundary presentations recover native strips

The displayed branes are the original ordinary or cylindrical presentations.
Their actual Lagrangian embeddings are bundled before the richer compact
readout is chosen. That readout is chosen once; the section is constructed
from its inherited reference, and the same original G/F, section, weight,
state and physical map remain in every completed-zero recovery.

The generic assembly below takes the original positive weight and full end
jets. The presentation-specific consumers discharge those inputs from the
already retained original certificates. No Fredholm or frame certificate,
no chart equality, and no native-atlas premise is added.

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

/-- The actual construction result retains the original richer C and its
same-reference section packet. The support-retyped centre is related to
the original centre in the conclusion, and every recovered strip uses the
original support tracks and complete endpoint paths. -/
def CompactPresentedRecovery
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
          ∀ b : StripW1p δ P.reference.planes 4, b ∈ P.reference.tube.region →
            ∀ q : ℝ × HilbertParameters, q ∈ compactNeckNeighborhood p₀.1 →
              P.sectionMap (b, q) = 0 →
                b ∈ P.reference.tube.core ∧
                  ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
                    v.map = P.reference.tube.map b

/-- Bundle the actual original embeddings, change only the support proofs
of the original centre, then choose C and its given-reference P once.
No equality of independently selected references is assumed. -/
theorem exists_compactPresentedRecovery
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
    (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ : ℝ} (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ) :
    CompactPresentedRecovery low high hLow hHigh Qf Qr bf br p₀ u δ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowRange : range ⇑j₀ = L₀ := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using hlow
  have hHighRange : range ⇑j₁ = L₁ := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using hhigh
  let u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input.val output.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := fun t ↦ hLowRange.symm ▸ u.atLower t
      atUpper := fun t ↦ hHighRange.symm ▸ u.atUpper t
      smooth := u.smooth
      equation := u.equation
      finiteEnergy := u.finiteEnergy }
  have hEnd' : ContinuationStripFullEndJets u' δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, u'] using hEnd
  have hLow' : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      low.model (j₀ : low.carrier → (Dart Edge → UnitSphere)) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      high.model (j₁ : high.carrier → (Dart Edge → UnitSphere)) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  obtain ⟨C, P, hP, ⟨H⟩⟩ :=
    exists_retainedCompactSectionConstruction_with_geometry
      (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀)
      (j₀ := j₀) (j₁ := j₁) (u := u') hδ.le hEnd'
  dsimp only [CompactPresentedRecovery]
  refine ⟨hlow, hhigh, u', rfl, C, P, hP, ⟨H⟩, ?_⟩
  intro b hb q hq hZero
  obtain ⟨hCore, v, hv⟩ := P.native_of_completed_zero H
    hLow' hHigh' hδ hEnd' input.property.2.2.1 output.property.2.2.1 hb q hq hZero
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
  exact ⟨hCore, w, hv⟩

end Presented

section OriginalPresentations

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance compactRecoveryVertexBoundaryless :
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactRecoveryVertexManifold :
    IsManifold (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model ∞
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
local instance compactRecoveryStageBoundaryless (s : Finset E) :
    (nativeStageBrane s).model.Boundaryless :=
  inferInstanceAs (nativeStageModel s).Boundaryless
local instance compactRecoveryStageManifold (s : Finset E) :
    IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))

/-- The original ordinary physical presentation supplies positivity,
actual Lagrangian embeddings and every full original end jet. -/
theorem exists_ordinary_compactPresentedRecovery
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
    CompactPresentedRecovery
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  exact exists_compactPresentedRecovery
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s)
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding s)
    Qf Qr bf br p₀ (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
    (nativeStageBrane_support s) u hOrd.1.1
    (compactRelative_ordinary_fullEndJets G φ Aord s hOrd Qf Qr bf br p₀.1 p₀.2 u)

local instance compactRecoveryFinalVertexBoundaryless
    (A : StripData (sphereProductForm (Dart E))) :
    (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactRecoveryFinalVertexManifold
    (A : StripData (sphereProductForm (Dart E))) :
    IsManifold
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model ∞
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))

/-- The ordinary final-time presentation uses the original forward-flow
Lagrangian lower embedding and the same original ordinary weight. -/
theorem exists_ordinaryFinal_compactPresentedRecovery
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
    CompactPresentedRecovery
      (chordFinalLowerBrane (Aord.data s)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageBrane s)
      (ContinuationWeight.chordFlowForward_lagrangianEmbedding (Aord.data s)
        (sphereProductForm_isSymplectic (Dart E))
        (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  have hLowSupport :
      (chordFinalLowerBrane (Aord.data s)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).support =
          chordFinalLower (Aord.data s) G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
    rfl
  exact exists_compactPresentedRecovery
    (chordFinalLowerBrane (Aord.data s)
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
    (nativeStageBrane s)
    (ContinuationWeight.chordFlowForward_lagrangianEmbedding (Aord.data s)
      (sphereProductForm_isSymplectic (Dart E))
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
    (nativeStageParam_isLagrangianEmbedding s)
    Qf Qr bf br p₀ hLowSupport (nativeStageBrane_support s) u hOrd.1.1
    (compactRelative_ordinaryFinal_fullEndJets G φ Aord s hOrd
      Qf Qr bf br p₀.1 p₀.2 u)

omit [Fintype V] in
local instance compactRecoveryTraceBoundaryless
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    (nativeTraceEndStageBrane hR hsmall edge i).model.Boundaryless :=
  inferInstanceAs (nativeStageModel i.1).Boundaryless

omit [Fintype V] in
local instance compactRecoveryTraceManifold
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    IsManifold (nativeTraceEndStageBrane hR hsmall edge i).model ∞
      (nativeTraceEndStageBrane hR hsmall edge i).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))

/-- The original compact cylindrical physical presentation supplies the
actual upper embedding, its full original chord paths and the retained
positive spectral weight. -/
theorem exists_cylindricalPhysical_compactPresentedRecovery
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
    CompactPresentedRecovery
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR
        (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ u δ := by
  exact exists_compactPresentedRecovery
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR
      (Fact.out (p := R < 1 / 8)) edge i)
    Qf Qr bf br p₀ (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl u hCyl.1
    (compactRelative_cylindricalPhysical_fullEndJets G φ edge hRef upper hUpper
      hR a_cyl i hCyl Qf Qr bf br p₀.1 p₀.2 u)

/-- The original compact cylindrical final-time presentation uses its
actual final lower flow, actual upper trace brane and original positive
weight. The full endpoint paths are not replaced by evaluations. -/
theorem exists_cylindricalFinal_compactPresentedRecovery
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
    CompactPresentedRecovery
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
  have hLowSupport :
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a_cyl i)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).support =
          chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
    rfl
  exact exists_compactPresentedRecovery
    (chordFinalLowerBrane (originalHeightData hRef upper hUpper a_cyl i)
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (ContinuationWeight.chordFlowForward_lagrangianEmbedding
      (originalHeightData hRef upper hUpper a_cyl i)
      (sphereProductForm_isSymplectic (Dart E))
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
    (nativeTraceEndStageParam_isLagrangianEmbedding hR
      (Fact.out (p := R < 1 / 8)) edge i)
    Qf Qr bf br p₀ hLowSupport rfl u hCyl.1
    (compactRelative_cylindricalFinal_fullEndJets G φ edge hRef upper hUpper
      hR a_cyl i hCyl Qf Qr bf br p₀.1 p₀.2 u)

end OriginalPresentations
end JainFirst.Pairwise.NativeRelativeContinuationSection
