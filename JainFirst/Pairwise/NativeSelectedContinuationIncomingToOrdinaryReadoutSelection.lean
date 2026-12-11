module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.NativeInterface.V2.Strips

/-!
# Initial readout selection for the original incoming-to-ordinary family

UNCOMPILED research source. The complete original incoming and ordinary
chord carriers, actual Hamiltonian spectra and full end jets supply the
shared compact initial named-chart constructor before property-preserving
Sard selection. The same family, parameter, weight, branes, full endpoint
paths and complete chart/state witness are retained.

The forward ordinary-to-incoming provider is imported from its existing
initial-selection dependency, not redeclared here. No parameter is chosen
and no previously selected weak chart or state is enriched.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open Unconditional.OrdinaryStage GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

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
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance incomingToOrdinaryInitialFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxHeartbeats 160000 in
local instance incomingToOrdinaryInitialJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



/-- All full original fibres in the incoming-to-ordinary compact direction. -/
def IncomingToOrdinaryFamilyRegularWithReadout (K : CompactContinuationFamily B A)
    (δ : ℝ) (b : HilbertParameters) : Prop :=
  ∀ (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y).support) (fun _ ↦ X) (fun _ ↦ Y)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)




/-- The reverse direction retains the identical original family and state. -/
theorem IncomingToOrdinaryFamilyRegularWithReadout.toIncomingToOrdinaryFamilyRegular
    {K : CompactContinuationFamily B A} {b : HilbertParameters}
    (h : IncomingToOrdinaryFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC P s K δ b) :
    IncomingToOrdinaryFamilyRegular G φ edge hRef upper hUpper hR aC P s K δ b := by
  intro input output u
  exact (h input output u).toNativeRegularAt

include hOrd hCyl



theorem residual_retainedIncomingToOrdinaryPhysical_regular_withReadoutGeometry
    (K : CompactContinuationFamily B A)
    (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Y).support) (fun _ ↦ X) (fun _ ↦ Y)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨_,hWeightMinus,hSpecMinus,_⟩ := (hCyl.2 (s,false)).2.2.1 output
  obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := ordinaryCompactSpectra_at_retainedWeight G φ P (hOrd P) s
    (ordinaryStage_is_base_or_height_of_chord G φ P s input) input
  let input' := ordinaryChord_asCompactIncoming G edge hR s input
  have hSpecPlus' : EndSpectralRealization A X Y (chordFlow A 0) input' gapPlus :=
    incomingRegular_spectral_of_sameChord
      (g := input) (g' := input') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s).symm hSpecPlus
  apply residual_compactTraceEndPhysical_regular_withReadoutGeometry G φ edge hR small (s,false) K
    (input := input') (output := output) hWeightPlus hWeightMinus hSpecPlus' hSpecMinus
  intro b u
  exact (ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC hOrd hCyl).2.1
    P s (s,false) K b _ _ (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,hTrack⟩) u

variable {U : Set (Dart E → UnitSphere)} {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
  (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)
include hQ


/-- Complete original endpoint carriers, in the reverse compact direction. -/
theorem residual_IncomingToOrdinaryFamilyRegularWithReadout
    (K : CompactContinuationFamily B A) :
    ∀ᶠ b in residual HilbertParameters,
      IncomingToOrdinaryFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC P s K δ b := by
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge B (s,false)) :=
    retainedCompactPhysical_chords_finite G φ edge hRef upper hUpper hR aC (s,false) hQ
  let _ : Finite (mixedStageChord G A s) := chordFiniteness G φ a F aL P s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_retainedIncomingToOrdinaryPhysical_regular_withReadoutGeometry G φ edge hRef upper hUpper hR aC
    hOrd hCyl P s K input output

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
