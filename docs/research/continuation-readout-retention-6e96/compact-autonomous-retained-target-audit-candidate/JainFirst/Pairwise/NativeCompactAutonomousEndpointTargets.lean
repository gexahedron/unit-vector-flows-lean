module

public import JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactWeightProjection
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Unconditional.ContinuationWeight.Interfaces
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# Retained compact endpoint certificates select the original autonomous target

These three initial-choice callers discharge the spectral and end-jet
inputs of the retained-target constructor from the original selected-member
or seed compact certificate.  They keep the same supplied weight, original
member parameter, stage, height axes, full endpoint paths and named branes.

The selected physical member may have a nonzero Hamiltonian.  The original
final-frame caller uses its genuine zero-Hamiltonian datum and its genuinely
moved lower brane; neither the physical datum nor the unmoved lower brane is
substituted.  No new weight is selected after these certificates.

The returned predicate contains one retained packet P, its full original
brane identities and map, full SectionRealized, and equality of the target
completed derivative with P.linearization.  An already fixed endpoint
target is not replaced by this existential output.  Consumer adoption,
directional/phase/cut estimates and compilation remain separate obligations.
This isolated research source has not been compiled.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  NativeRelativeContinuation NativeRelativeContinuationSection
  NativeSelectedContinuationFredholm NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalMemberCapAssembly GraphTrace
  CylindricalGraphBraneAttachment
  Unconditional.ContinuationData Unconditional.ContinuationWeight
  Unconditional.ContinuationNearbyCoordinates
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The original selected compact member supplies both end spectra and
rates at the already retained δ.  The member p, stage i and families are
unchanged, including the full nonzero Hamiltonian. -/
theorem exists_selectedCompactAutonomousRetainedTarget
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output) :
    RetainedAutonomousTargetAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  exact exists_originalAutonomousRetainedPacket Vertex
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    Qf Qr bf br c (graphBranes_support G φ Floer.V2.Label.vertex) rfl u
    (hGap i input).1 (hGap i output).1 (hGap i input).2.1 (hGap i output).2.1
    (selectedCompactEndpointEndJets G φ edge hRate p i)

/-- The literal original height datum uses the two spectra and rates in
its original common-weight certificate.  No Hamiltonian-zero hypothesis
or replacement of the original axes is used. -/
theorem exists_originalHeightAutonomousRetainedTarget
    (edge : E) {Jref : SmoothAlmostComplexStructure Model Target}
    (hRef : Form.Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Model Target)
    (hUpper : ∀ i, Form.Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (originalHeightData hRef upper hUpper a i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalHeightData hRef upper hUpper a i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a i) i}
    (u : Strip (originalHeightData hRef upper hUpper a i) input output) :
    RetainedAutonomousTargetAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  obtain ⟨gapPlus, hWeightPlus, hSpecPlus, _⟩ := (hCyl.2 i).2.2.1 input
  obtain ⟨gapMinus, hWeightMinus, hSpecMinus, _⟩ := (hCyl.2 i).2.2.1 output
  exact exists_originalAutonomousRetainedPacket Vertex
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    Qf Qr bf br c (graphBranes_support G φ Floer.V2.Label.vertex) rfl u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus
    (cylindricalPhysicalEndpointEndJets G φ edge hRef upper hUpper hR a i hCyl)

/-- The literal original final datum retains its moved full lower brane
and both actual final-frame chord paths.  Its identity-flow certificate is
converted using this datum's proved zero Hamiltonian, at the same gaps. -/
theorem exists_originalFinalAutonomousRetainedTarget
    (edge : E) {Jref : SmoothAlmostComplexStructure Model Target}
    (hRef : Form.Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Model Target)
    (hUpper : ∀ i, Form.Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (originalFinalData hRef upper hUpper a i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalFinalData hRef upper hUpper a i))
    (bf br c : HilbertParameters)
    {input output : HamiltonianChord (originalFinalData hRef upper hUpper a i)
      (chordFinalLower (originalHeightData hRef upper hUpper a i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support}
    (u : Strip (originalFinalData hRef upper hUpper a i) input output) :
    RetainedAutonomousTargetAt
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a i) Vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  let A := originalHeightData hRef upper hUpper a i
  let A' := originalFinalData hRef upper hUpper a i
  let Low := chordFinalLowerBrane A Vertex
  let High := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
  let _ : Low.model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold Low.model ∞ Low.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : High.model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold High.model ∞ High.carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  have hLow : (hω).isNondegenerate.IsLagrangianEmbedding Low.model Low.embedding :=
    chordFlowForward_lagrangianEmbedding A hω (Floer.V4.graphBranes_valid G φ _).2.1
  have hLowSupport : Low.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  let input₀ : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge A i :=
    (chordFinalFrameChordEquiv A hω).symm input
  let output₀ : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge A i :=
    (chordFinalFrameChordEquiv A hω).symm output
  have hInput : chordFinalFrameChord A hω input₀ = input := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv A hω).apply_symm_apply input
  have hOutput : chordFinalFrameChord A hω output₀ = output := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv A hω).apply_symm_apply output
  obtain ⟨gapPlus, hWeightPlus, _, hFinalPlus⟩ := (hCyl.2 i).2.2.1 input₀
  obtain ⟨gapMinus, hWeightMinus, _, hFinalMinus⟩ := (hCyl.2 i).2.2.1 output₀
  have hSpecPlus : EndSpectralRealization A' Low High (chordFlow A' 0) input gapPlus := by
    have hs := compactSpectral_of_identityFlow A' (hω).isNondegenerate
      (originalFinalData_hamiltonian hRef upper hUpper a i)
      (chordFinalFrameChord A hω input₀) Low High hFinalPlus
    rw [hInput] at hs
    exact hs
  have hSpecMinus : EndSpectralRealization A' Low High (chordFlow A' 0) output gapMinus := by
    have hs := compactSpectral_of_identityFlow A' (hω).isNondegenerate
      (originalFinalData_hamiltonian hRef upper hUpper a i)
      (chordFinalFrameChord A hω output₀) Low High hFinalMinus
    rw [hOutput] at hs
    exact hs
  exact exists_originalAutonomousRetainedPacket Low High hLow
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    Qf Qr bf br c hLowSupport rfl u hWeightPlus hWeightMinus hSpecPlus hSpecMinus
    (cylindricalFinalEndpointEndJets G φ edge hRef upper hUpper hR a i hCyl)

end JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget
