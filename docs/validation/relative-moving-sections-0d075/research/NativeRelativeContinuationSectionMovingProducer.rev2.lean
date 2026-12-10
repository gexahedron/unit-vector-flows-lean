module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoverage

/-!
# Research revision 2: retain the actual moving-section construction

This is a NEW uncompiled revision, outside the active implementation manifest.
It was reconstructed from published supplier sources while the workspace was
unavailable. It is not a byte-for-byte recovery of the earlier Producer draft
with SHA-256 63db774af4c5f4f118658ace5042907e1400079369bb792d830f658c888b1628.

The construction chooses one original reference chart and one full coefficient
pair for that chart. It retains their literal section, linearization and
construction-time attachment before projecting to the original section statement.
No previously erased existential chart is identified with an independent choice.
The packet does not provide the peer-owned same-frame Fredholm construction.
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

local instance movingProducerRevisionTwoTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingProducerRevisionTwoTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

/-- Exactly the original nine-conjunct selected-section predicate, now
indexed by its particular reference chart and displayed operators. -/
def RetainedMovingSectionProperties {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
    (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
    (L : StripW1p δ C.planes 4 →L[ℝ] TargetLp)
    (Bparam : Parameter →L[ℝ] TargetLp) : Prop :=
    ContDiffOn ℝ ∞ Ψ (C.tube.region ×ˢ (univ : Set Parameter)) ∧
    Ψ (0, p₀) = 0 ∧
    HasFDerivAt (fun b ↦ Ψ (b, p₀)) L 0 ∧
    HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) ∧
    (∀ b : StripW1p δ C.planes 4, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        (relativeMovingTube WB forward C.tube p₀.1 p₀.1).continuationPrincipalInFrame
          (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
      fderiv ℝ ((relativeMovingTube WB forward C.tube p₀.1 p₀.1).continuationZerothResidualInFrame
        (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1) ∧
    (∀ q : Parameter, Bparam q =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun r : Parameter ↦
        ((relativeMovingTube WB forward C.tube p₀.1 r.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
            ((relativeMovingTube WB forward C.tube p₀.1 r.1).map 0) z)) p₀ q) ∧
    (∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      ContMDiffOn 𝓘(ℝ, Point) Model ∞
        (stripMap ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b)) Floer.closedStrip ∧
      Ψ (b, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (relativeMovingTube WB forward C.tube p₀.1 q.1).frame b z
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
            ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b) z)) ∧
    (∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b, q) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
          ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b) z = 0) ∧
    (∀ b ∈ C.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b, q) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
        SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationPrincipalInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ
              (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationZerothResidualInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ = 0)

/-- One actual construction, retaining the same reference, coefficient pair,
section, state linearization and original endpoint-rate witnesses. -/
structure RetainedMovingSectionConstruction
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
    {forward : Bool}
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
    (δ : ℝ) where
  reference : RetainedMovingReferenceReadout hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ
  sectionMap : StripW1p δ reference.planes 4 × Parameter → TargetLp
  linearization : StripW1p δ reference.planes 4 →L[ℝ] TargetLp
  parameterDerivative : Parameter →L[ℝ] TargetLp
  coefficients : RetainedMovingSectionCoefficients hQ W s p b
    Kplus Kminus bplus bminus p₀ u reference sectionMap linearization
  outgoingRates : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ
  incomingRates : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ
  properties : RetainedMovingSectionProperties
    (hQ := hQ) (W := W) (s := s) (p := p) (b := b)
    (Kplus := Kplus) (Kminus := Kminus) (bplus := bplus) (bminus := bminus)
    (p₀ := p₀) (input := input) (output := output) (u := u)
    reference sectionMap linearization parameterDerivative

/-- Construct the retained packet from the original hypotheses. C is chosen
once, and the full G/F pair is chosen once for that very C. Both equalities in
the coefficient attachment are definitional for the displayed Ψ and L. -/
theorem exists_retainedMovingSectionConstruction
    {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    Nonempty (RetainedMovingSectionConstruction hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ) := by
  obtain ⟨C⟩ := exists_retainedMovingReferenceReadout hQ W s p b
    Kplus Kminus bplus bminus p₀ u hδ outgoing incoming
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
  }⟩

variable {δ : ℝ}
  (P : RetainedMovingSectionConstruction hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

include P in
/-- Forget only the stronger attachment, preserving the very same witnesses
in the original selected-section statement. -/
theorem RetainedMovingSectionConstruction.to_nativeSectionAt :
    RetainedMovingNativeSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  exact ⟨P.reference, P.sectionMap, P.linearization, P.parameterDerivative, P.properties⟩

/-- Every completed zero of this packet recovers the literal native strip,
using the original endpoint-rate witnesses retained in the packet. -/
theorem RetainedMovingSectionConstruction.native_of_completed_zero
    {v : StripW1p δ P.reference.planes 4} (hv : v ∈ P.reference.tube.region)
    (q : Parameter) (hq : q ∈ movingNeckNeighborhood p₀.1)
    (hZero : P.sectionMap (v, q) = 0) :
    ∃ w : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
      (lowerTrack G edge hRef Up hUp WB a forward q.1)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
      w.map = (relativeMovingTube WB forward P.reference.tube p₀.1 q.1).map v := by
  exact RetainedMovingSectionCoefficients.native_of_completed_zero
    hQ W s p b Kplus Kminus bplus bminus p₀ u P.reference P.coefficients
    P.outgoingRates P.incomingRates hv q hq hZero

/-- Joint compact-open native coverage returns a state of the same original
reference tube. The bound is on its full bounded value, and the neighbourhood
is fixed before the candidate strip or its individual decay certificate. -/
theorem RetainedMovingSectionConstruction.exists_joint_native_coverage :
    ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀, u.map) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood p₀.1) ∧
      ∀ q (v : ContinuationStrip
        (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
        (lowerTrack G edge hRef Up hUp WB a forward q.1)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        (q, v.map) ∈ O →
        ∃ x ∈ P.reference.tube.region, x ∈ P.reference.tube.core ∧
          ‖P.reference.tube.fullBoundedValue x‖ < r ∧
          (relativeMovingTube WB forward P.reference.tube p₀.1 q.1).map x = v.map ∧
          P.sectionMap (x, q) = 0 := by
  exact RetainedMovingSectionCoefficients.exists_joint_native_coverage
    hQ W s p b Kplus Kminus bplus bminus p₀ u P.reference P.coefficients
    P.outgoingRates P.incomingRates

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
