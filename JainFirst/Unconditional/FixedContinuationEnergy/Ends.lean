module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactEnds

public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexCases
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCylindrical
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Unconditional.FixedContinuationEnergy.Vertex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexEnds
public import JainFirst.Pairwise.NativeStageClosedArea

/-! Both the physical and final-time compact problems use their own exact branes. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData
open Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (aC : Dart E → Vec3)
  (i : Finset E × Bool) {δ : ℝ}
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge i
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => originalHeightData hRef upper hUpper aC i
local notation "B" => originalFinalData hRef upper hUpper aC i
local notation "σ" => sphereProductForm_isSymplectic (Dart E)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
local instance energyEndsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.FixedContinuationEnergy

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

def CompactPhysicalFamilyBounded (K : CompactContinuationFamily A A) (δ : ℝ)
    (b : HilbertParameters) : Prop :=
  ∀ (input output : nativeTraceEndFamilyChord G hR small edge A i),
    CompactBound (Z := Jet) X Y K.family δ b input output

def CompactFinalFamilyBounded (K : CompactContinuationFamily B B) (δ : ℝ)
    (b : HilbertParameters) : Prop :=
  ∀ (input output : HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support),
    CompactBound (Z := Jet) (chordFinalLowerBrane A X) Y K.family δ b input output

include hCyl

theorem physical_bounded (K : CompactContinuationFamily A A) (b : HilbertParameters)
    (hi : CompactPhysicalFamilyIndexed G φ edge hRef upper hUpper hR aC i K δ b) :
    CompactPhysicalFamilyBounded G φ edge hRef upper hUpper hR aC i K δ b := by
  intro input output
  refine compact_bound X Y K.family δ b input output
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge i)
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge A i) (hi input output) ?_
  intro u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
    input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩

theorem final_bounded (K : CompactContinuationFamily B B) (b : HilbertParameters)
    (hi : CompactFinalFamilyIndexed G φ edge hRef upper hUpper hR aC i K δ b) :
    CompactFinalFamilyBounded G φ edge hRef upper hUpper hR aC i K δ b := by
  intro input output
  have he : (chordFinalLowerBrane A X).support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  refine compact_bound (chordFinalLowerBrane A X) Y K.family δ b input output he rfl
    (moving_valid A X (Floer.V4.graphBranes_valid G φ _) 1)
    (nativeTraceEndStageBrane_valid hR small edge i)
    (final_calibrated G φ A) (trace_calibrated G φ hR small edge A i) (hi input output) ?_
  intro u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
    input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
