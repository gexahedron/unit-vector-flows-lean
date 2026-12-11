module

public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCylindrical
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# Original cylindrical compact cases of relative Fredholmness

The seed physical and literal final-time fixed pairs use the original
compact endpoint certificates. The forward and reverse families retain
their actual middle datum and their original selected members. The incoming
presentation is transported along the proved equality of its boundary brane,
leaving the full chords and the entire native solution map unchanged.

Together with CompactSelected and MovingAttachment these cases cover both
round-trip orientations of the nine original PaperContinuation constructors.
No section, state operator, Fredholm witness or new analytic hypothesis is
supplied by these wrappers.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Unconditional.ContinuationData Unconditional.ContinuationWeight
  Unconditional.ContinuationNearbyCoordinates Unconditional.OrdinaryStage
  _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeSelectedContinuationFredholm
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Parameter" => ℝ × HilbertParameters

section Cylindrical

variable (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a : Dart E → Vec3)
  (i : Finset E × Bool) {δ : ℝ}
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "TraceEnd" => nativeTraceEndStageBrane hR small edge i
local notation "A" => originalHeightData hRef upper hUpper a i
local notation "Afinal" => originalFinalData hRef upper hUpper a i

include hCyl

/-- The original physical cylindrical endpoint closes either round-trip
orientation, at its unchanged weight and full pair of endpoint chords. -/
theorem exists_cylindricalPhysicalRelative_geometricFredholm
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (p₀ : Parameter)
    {input output : nativeTraceEndFamilyChord G hR small edge A i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (TraceEnd).support)
      input.val output.val) :
    OriginalCompactRelativeFredholmAt Vertex TraceEnd Qf Qr bf br p₀ δ
      u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge i).1
  obtain ⟨_, hWeightPlus, hSpecPlus, _⟩ := (hCyl.2 i).2.2.1 input
  obtain ⟨_, hWeightMinus, hSpecMinus, _⟩ := (hCyl.2 i).2.2.1 output
  exact exists_originalCompactRelativeFredholm_of_endpointSupplier
    Vertex TraceEnd (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR small edge i).2.1
    Qf Qr bf br p₀ (graphBranes_support G φ Floer.V2.Label.vertex) rfl u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus
    (cylindricalPhysicalEndpointEndJets G φ edge hRef upper hUpper hR a i hCyl)

/-- The literal final-time cylindrical pair has its own moved lower
brane. Its full original final chords and their spectra are used directly;
no physical lower brane or independently moved brane is substituted. -/
theorem exists_cylindricalFinalRelative_geometricFredholm
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) Afinal B)
    (Qr : CompactContinuationFamily (E := E) B Afinal)
    (bf br : HilbertParameters) (p₀ : Parameter)
    {input output : HamiltonianChord Afinal
      (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ chordFinalLower A G.vertexConstraint) (fun _ ↦ (TraceEnd).support)
      input.val output.val) :
    OriginalCompactRelativeFredholmAt (chordFinalLowerBrane A Vertex) TraceEnd
      Qf Qr bf br p₀ δ u.map input.val output.val := by
  let Low := chordFinalLowerBrane A Vertex
  let _ : Low.model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold Low.model ∞ Low.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge i).1
  have hLow : (hω).isNondegenerate.IsLagrangianEmbedding Low.model Low.embedding :=
    chordFlowForward_lagrangianEmbedding A (hω) (Floer.V4.graphBranes_valid G φ _).2.1
  have hLowSupport : Low.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  obtain ⟨_, hWeightPlus, hSpecPlus⟩ :=
    retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR a i hCyl input
  obtain ⟨_, hWeightMinus, hSpecMinus⟩ :=
    retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR a i hCyl output
  exact exists_originalCompactRelativeFredholm_of_endpointSupplier
    Low TraceEnd hLow (nativeTraceEndStageBrane_valid hR small edge i).2.1
    Qf Qr bf br p₀ hLowSupport rfl u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus
    (cylindricalFinalEndpointEndJets G φ edge hRef upper hUpper hR a i hCyl)

end Cylindrical

section Incoming

variable (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
local notation "small" => Fact.out (p := R < 1 / 8)

/-- Present an ordinary outer endpoint on the identical original incoming
trace brane. This covers the ordinary side of both seed and selected incoming
comparisons, in either round-trip orientation, with arbitrary original middle
datum B. The carrier casts keep both chord maps and u.map literally unchanged. -/
theorem exists_ordinaryIncomingRelative_geometricFredholm
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (P : OrdinaryStageFamily G φ a F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P δ) (s : Finset E)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (P.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P.data s))
    (bf br : HilbertParameters) (p₀ : Parameter)
    {input output : HamiltonianChord (P.data s) G.vertexConstraint
      (nativeTraceEndStageBrane hR small edge (s,false)).support}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR small edge (s,false)).support)
      input.val output.val) :
    OriginalCompactRelativeFredholmAt Vertex (nativeTraceEndStageBrane hR small edge (s,false))
      Qf Qr bf br p₀ δ u.map input.val output.val := by
  have hBrane := NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane
    edge hR small s
  have hSupport : (nativeTraceEndStageBrane hR small edge (s,false)).support = edgeStage s := by
    rw [hBrane, nativeStageBrane_support]
  let input' : mixedStageChord G (P.data s) s :=
    ⟨input.val, input.property.1, hSupport ▸ input.property.2.1, input.property.2.2⟩
  let output' : mixedStageChord G (P.data s) s :=
    ⟨output.val, output.property.1, hSupport ▸ output.property.2.1, output.property.2.2⟩
  let u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input'.val output'.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := u.atLower
      atUpper := fun t ↦ hSupport ▸ u.atUpper t
      smooth := u.smooth
      equation := u.equation
      finiteEnergy := u.finiteEnergy }
  have h := exists_ordinaryRelative_geometricFredholm G φ P hWeight s Qf Qr bf br p₀ u'
  simpa only [hBrane, u', input', output'] using h

end Incoming

end JainFirst.Unconditional.RelativeContinuationFredholm
