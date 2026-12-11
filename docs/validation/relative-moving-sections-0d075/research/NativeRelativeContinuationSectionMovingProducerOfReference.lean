module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingProducer

/-!
# Research draft: retain a supplied original reference chart

Uncompiled and outside the active implementation manifest. This adapter starts
from a GIVEN exact RetainedMovingReferenceReadout C. Its proof reuses the frozen
Producer revision 2 construction after the reference-selection step: it chooses
the full G/F pair once for C, defines the same literal section and linearization,
and retains their construction-time attachment and original endpoint rates.

The resulting packet has reference exactly C, with the equality proved by rfl.
No extra nonnegative-weight premise is needed after C is supplied. This does
not construct a retained readout from a separately certified tube or assert
that an arbitrary earlier packet is certified by the index/frame work.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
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

local instance movingProducerOfReferenceTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingProducerOfReferenceTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

/-- Construct the complete moving-section packet for a supplied original
reference chart. No independent reference, frame, tube or completion is chosen.
The original rates are retained for the later native recovery and coverage. -/
theorem exists_retainedMovingSectionConstruction_with_reference
    {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∃ P : RetainedMovingSectionConstruction hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ,
      P.reference = C := by
  have hform : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨Gcoef, Fcoef, hG, hF, hGn, hFn⟩ :=
    moving_coefficients_of_retained_readout WB forward hform
      Kplus.family Kminus.family bplus bminus C.tube p₀.1
      C.readout C.readout_smooth C.clock C.clock_smooth C.feature
      C.feature_smooth C.clock_eq C.readout_eq C.background C.backgroundDomain
      C.background_mem C.background_jet C.coefficientDomain
  let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
    C.backgroundDomain_open p₀ Gcoef Fcoef hG hF (|p₀.1| + 3)
  let L := C.tube.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
    (fun x ↦ Gcoef (p₀, x)) (fun x ↦ Fcoef (p₀, x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  let A : RetainedMovingSectionCoefficients hQ W s p b
      Kplus Kminus bplus bminus p₀ u C Ψ L :=
    RetainedMovingSectionCoefficients.ofCoefficients
      hQ W s p b Kplus Kminus bplus bminus p₀ u C Gcoef Fcoef hG hF hGn hFn
  obtain ⟨hSmooth, hL, hCore, _, _⟩ :=
    moving_section_realizes WB forward Kplus.family Kminus.family bplus bminus
      C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
      Gcoef Fcoef hG hF C.background_mem hGn hFn
  obtain ⟨hZero, Bparam, hTotal, hParam⟩ :=
    moving_section_jointAtCenter WB forward Kplus.family Kminus.family bplus bminus
      C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
      Gcoef Fcoef hG hF C.background_mem hGn hFn
  have hState := moving_stateDerivative_native WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
    Gcoef Fcoef hG hF C.background_mem hGn hFn
  have hFreeze := moving_coefficient_freeze WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ C.background Fcoef hFn
  have hMap : (C.tube.postcomposeContinuationGauge
      (relativeContinuationTubeGauge (D := RemainingDart edge) WB forward p₀.1 p₀.1)).map 0 =
        u.map := by
    change (relativeMovingTube WB forward C.tube p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  have hProperties : RetainedMovingSectionProperties
      (hQ := hQ) (W := W) (s := s) (p := p) (b := b)
      (Kplus := Kplus) (Kminus := Kminus) (bplus := bplus) (bminus := bminus)
      (p₀ := p₀) (input := input) (output := output) (u := u) C Ψ L Bparam := by
    refine ⟨hSmooth, hZero, hL, hTotal, hState, hParam, hCore, ?_, ?_⟩
    · intro v hv q hq
      exact C.tube.nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation
        (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
        p₀ (fun r : Parameter ↦
          relativeContinuationTubeGauge (D := RemainingDart edge) WB forward p₀.1 r.1)
        u hMap C.background C.backgroundDomain C.backgroundDomain_open Gcoef Fcoef hG hF
        C.background_mem (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
        hGn hFn (|p₀.1| + 3) hFreeze hv q hq
    · intro v hv q hq hzero
      exact C.tube.nativeRelativeContinuation_gauge_completed_zero_weakEquation
        (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
        p₀ (fun r : Parameter ↦
          relativeContinuationTubeGauge (D := RemainingDart edge) WB forward p₀.1 r.1)
        u hMap C.background C.backgroundDomain C.backgroundDomain_open Gcoef Fcoef hG hF
        C.background_mem (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
        hGn hFn (|p₀.1| + 3) hFreeze hv q hq hzero
  exact ⟨{
    reference := C
    sectionMap := Ψ
    linearization := L
    parameterDerivative := Bparam
    coefficients := A
    outgoingRates := outgoing
    incomingRates := incoming
    properties := hProperties
  }, rfl⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
