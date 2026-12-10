module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Original
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Construct the original moving charts from retained native geometry

The existing retained reference readout supplies the actual weighted tube,
full original chords, moving and fixed boundary supports, and tangent trace
identifications. Its finite feature readout produces the joint coefficients.
These data assemble the exact OriginalMovingChart used by selection.

The second theorem obtains that readout from the retained endpoint spectral
rate certificates. No new section, derivative, regularity, chart geometry,
or coefficient-realization premise is added. The same original centre,
weight, tube, trace planes, background and domain are retained explicitly.
Fredholmness, universal onto-ness and countable coverage remain separate
analytic predecessors and are not asserted by chart construction.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V Edge : Type} [Fintype V] [Fintype Edge] [DecidableEq Edge]
  {G : Graph V Edge} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : Edge}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart Edge → Vec3} {Uend : Set (Dart Edge → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "FeatureJet" => ReferenceJet RD
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart Edge)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance retainedConstructTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance retainedConstructTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily hRef Up hUp a Uend}
  (hQ : EndMembers G φ edge hRef Up hUp hR a Uend Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset Edge) (p b : Λ)

local notation "WB" => JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef Up hUp hR WB s a
    (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef Up hUp hR WB s a
    (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ) (p₀ : Parameter)
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kfirst.family Ksecond.family bfirst bsecond p₀.1 p₀.2)
    (lowerTrack G edge hRef Up hUp WB a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  (δ : ℝ)

private local instance constructStateNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

private local instance constructStateParameterNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ ((StripW1p δ planes 4) × Parameter) :=
  Prod.normedSpace

/-- Assemble the exact original selection chart from its already constructed
retained readout. The coefficients are produced from that same readout.
The unchanged tube and its trace spaces are retained as explicit equalities. -/
theorem exists_originalMovingChart_of_retainedReadout
    (C₀ : RetainedMovingReferenceReadout hQ W s p b
      Kfirst Ksecond bfirst bsecond p₀ u δ) :
    ∃ C : OriginalMovingChart hQ W Kfirst Ksecond bfirst bsecond
        δ input output FeatureJet,
      C.centreParameter = p₀ ∧
      C.planes = C₀.planes ∧
      HEq C.tube C₀.tube ∧
      C.background = C₀.background ∧
      C.coefficientDomain = C₀.backgroundDomain ∧
      C.physicalMap p₀.1 0 = u.map := by
  have hform : (JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨principal, zeroth, hPrincipal, hZeroth, hPrincipalNative, hZerothNative⟩ :=
    moving_coefficients_of_retained_readout WB forward hform
      Kfirst.family Ksecond.family bfirst bsecond C₀.tube p₀.1
      C₀.readout C₀.readout_smooth C₀.clock C₀.clock_smooth C₀.feature
      C₀.feature_smooth C₀.clock_eq C₀.readout_eq C₀.background C₀.backgroundDomain
      C₀.background_mem C₀.background_jet C₀.coefficientDomain
  let C : OriginalMovingChart hQ W Kfirst Ksecond bfirst bsecond
      δ input output FeatureJet := {
    centreParameter := p₀
    planes := C₀.planes
    tube := C₀.tube
    centre := u
    centre_map := C₀.map_zero
    full_ends := C₀.ends
    full_sides := by
      intro x hx q _ z
      exact MovingReferenceReadout.relativeTube_sides WB forward C₀ q.1 x hx z
    lower_tangent := by
      intro x hx q _ z v
      exact RetainedMovingReferenceReadout.actualLowerTangent
        hQ W s p b Kfirst Ksecond bfirst bsecond p₀ u C₀ q.1 x hx z v
    upper_tangent := by
      intro x hx q _ z v
      exact RetainedMovingReferenceReadout.actualUpperTangent
        hQ W s p b Kfirst Ksecond bfirst bsecond p₀ u C₀ q.1 x hx z v
    background := C₀.background
    coefficientDomain := C₀.backgroundDomain
    coefficientDomain_open := C₀.backgroundDomain_open
    principal := principal
    zeroth := zeroth
    principal_smooth := hPrincipal
    zeroth_smooth := hZeroth
    background_mem := C₀.background_mem
    principal_native := hPrincipalNative
    zeroth_native := hZerothNative }
  refine ⟨C, rfl, rfl, HEq.rfl, rfl, rfl, ?_⟩
  change (relativeMovingTube WB forward C₀.tube p₀.1 p₀.1).map 0 = u.map
  rw [relativeMovingTube_map_reference]
  exact C₀.map_zero

/-- The original endpoint spectral-rate certificates construct the whole
selection chart at every native centre of the retained moving family.
No chart, trace-plane, smoothness or coefficient packet is assumed. The
readout obtained from the existing producer and its exact original tube
are retained together in the conclusion. -/
theorem exists_originalMovingChart_of_retainedRates
    (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∃ (C₀ : RetainedMovingReferenceReadout hQ W s p b
        Kfirst Ksecond bfirst bsecond p₀ u δ)
      (C : OriginalMovingChart hQ W Kfirst Ksecond bfirst bsecond
        δ input output FeatureJet),
      C.centreParameter = p₀ ∧
      C.planes = C₀.planes ∧
      HEq C.tube C₀.tube ∧
      C.background = C₀.background ∧
      C.coefficientDomain = C₀.backgroundDomain ∧
      C.physicalMap p₀.1 0 = u.map := by
  obtain ⟨C₀⟩ := exists_retainedMovingReferenceReadout
    hQ W s p b Kfirst Ksecond bfirst bsecond p₀ u hδ outgoing incoming
  exact ⟨C₀, exists_originalMovingChart_of_retainedReadout
    hQ W s p b Kfirst Ksecond bfirst bsecond p₀ u δ C₀⟩

end JainFirst.Unconditional.RelativeHomotopyRegularity
