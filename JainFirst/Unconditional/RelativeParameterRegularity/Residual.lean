module

public import JainFirst.Unconditional.RelativeParameterRegularity.Moving
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

@[expose] public noncomputable section

open Filter TopologicalSpace Function Topology Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise JainFirst.Unconditional.RelativeHomotopyChartCover
open JainFirst.Pairwise.NativeRelativeContinuationUniversal
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingResidualTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingResidualTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

variable {δ : ℝ}
  (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  (hIncoming : forward = false → edge ∉ s) (hδ : 0 < δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

local notation "Fam" => (fun q : Parameter ↦
  translatedData Kplus.family Kminus.family bplus bminus (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun q : Parameter ↦ lowerTrack G edge hRef Up hUp WB a forward (Prod.fst q))
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ BraneData.support (upperBrane edge hR s))
local notation "Z" => NativeCarrier Fam Lo Hi (Subtype.val input) (Subtype.val output)
local notation "point" => nativePoint Fam Lo Hi (Subtype.val input) (Subtype.val output)
local notation "Reg" => MovingRegularAt hQ W s p b Kplus Kminus bplus bminus
  (input := input) (output := output) S hStage hIncoming hδ outgoing incoming

/-- Regularity for all native solutions with one ordered pair of full
chords. The only parameter tested is the relative Hilbert pair. -/
def MovingFibreRegular (c : Λ × Λ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∀ v : ContinuationStrip (Fam (t,c)) (Lo (t,c)) (Hi (t,c)) input.val output.val,
      Reg (point (t,c) v)

/-- Positive-neck local tests admit a countable subcover in the original
topology. At zero the adopted identity section works for every c. -/
theorem residual_moving_fibre :
    ∀ᶠ c in residual (Λ × Λ), MovingFibreRegular hQ W s p b Kplus Kminus bplus bminus
      (input := input) (output := output) S hStage hIncoming hδ outgoing incoming c := by
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  exact residual_native_relative Fam Lo Hi input.val output.val Reg
    (fun r v ht ↦ moving_local_regular_parameters hQ W s p b Kplus Kminus bplus bminus
      r (input := input) (output := output) v S hStage hIncoming hδ outgoing incoming ht)
    (fun r v ht ↦ moving_face_regular hQ W s p b Kplus Kminus bplus bminus
      r (input := input) (output := output) v S hStage hIncoming hδ outgoing incoming ht)

end JainFirst.Unconditional.RelativeParameterRegularity
