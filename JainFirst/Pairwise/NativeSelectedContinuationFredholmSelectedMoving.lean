module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingSpectra
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedCap
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBaseline
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-! Both paper comparison directions at the actual retained member of the
original packet. The selected original weight provides the gap bounds for
the actual outgoing/incoming boundary fibres without selecting any new
comparison datum or abstract Fredholm operator. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open NativeCylindricalEdgeFirst GraphTrace NativeSelectedContinuationFredholm
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph

open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "RD" => RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fredholmSelectedMovingRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmSelectedMovingRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmSelectedMovingRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmSelectedMovingRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmSelectedMovingRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmSelectedMovingContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

local instance fredholmSelectedMovingContinuationFredholmSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance fredholmSelectedMovingContinuationFredholmSelectedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The asserted Fredholm operator is the fixed-state derivative of the
actual original selected section for the same given solution and weight. -/
theorem selected_nativeContinuation_fredholm_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters)
    {input : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧ Ψ (0,c) = 0 ∧ HasFDerivAt (fun x ↦ Ψ (x,c)) L 0 ∧
      HasFDerivAt Ψ (L.coprod B) (0,c) ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S K.family c Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x,c)) 0).IsFredholm := by
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hWeight
  have hEnd := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    (hOutgoing s) (hIncoming s he) K c u
  exact selected_nativeContinuation_fredholm_of_actualSpectra hRef Up hUp WB s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g ↦ ((hOutgoing s) p b g).1) (fun g ↦ ((hIncoming s he) p b g).1) K c u hEnd

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_nativeContinuation_fredholm_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_nativeContinuation_fredholm_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
