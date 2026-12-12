module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming

public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.NativeInterface.V2.Strips

public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Unconditional.FixedContinuationEnergy.Vertex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexIncoming
public import JainFirst.Pairwise.NativeStageClosedArea

/-! Preserve the full chord in both directions across the fixed incoming pair. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open Unconditional.OrdinaryStage GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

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
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {δ : ℝ}
  (hOrd : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ)
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)
  (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge (s,false)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => P.data s
local notation "B" => originalHeightData hRef upper hUpper aC (s,false)

open NativeSelectedContinuationFredholm

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
local instance energyIncomingJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.FixedContinuationEnergy

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

def OrdinaryToIncomingFamilyBounded (K : CompactContinuationFamily A B)
    (δ : ℝ) (b : HilbertParameters) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s),
    CompactBound (Z := Jet) X Y K.family δ b input (ordinaryChord_asCompactIncoming G edge hR s output)

include hOrd hCyl in
theorem ordinaryToIncoming_bounded
    (K : CompactContinuationFamily A B) (b : HilbertParameters)
    (hi : OrdinaryToIncomingFamilyIndexed G φ edge hRef upper hUpper hR aC P s K δ b) :
    OrdinaryToIncomingFamilyBounded G φ edge hRef upper hUpper hR aC P s K δ b := by
  intro input output
  have hTrack := compactIncoming_support_eq edge hR s
  refine compact_bound X Y K.family δ b input (ordinaryChord_asCompactIncoming G edge hR s output)
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge (s,false))
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge A (s,false))
    (hi input output) ?_
  intro u
  exact (ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC hOrd hCyl).1
    P s (s,false) K b _ _ (fun _ _ ↦ ⟨rfl,hTrack⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) u

def IncomingToOrdinaryFamilyBounded (K : CompactContinuationFamily B A)
    (δ : ℝ) (b : HilbertParameters) : Prop :=
  ∀ (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)),
    CompactBound (Z := Jet) X Y K.family δ b (ordinaryChord_asCompactIncoming G edge hR s input) output

include hOrd hCyl in
theorem incomingToOrdinary_bounded
    (K : CompactContinuationFamily B A) (b : HilbertParameters)
    (hi : IncomingToOrdinaryFamilyIndexed G φ edge hRef upper hUpper hR aC P s K δ b) :
    IncomingToOrdinaryFamilyBounded G φ edge hRef upper hUpper hR aC P s K δ b := by
  intro input output
  have hTrack := compactIncoming_support_eq edge hR s
  refine compact_bound X Y K.family δ b (ordinaryChord_asCompactIncoming G edge hR s input) output
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge (s,false))
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge A (s,false))
    (hi input output) ?_
  intro u
  exact (ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC hOrd hCyl).2.1
    P s (s,false) K b _ _ (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,hTrack⟩) u


end JainFirst.Pairwise.NativeSelectedContinuationRegularity
