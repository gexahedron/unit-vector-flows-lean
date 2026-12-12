module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Application
public import JainFirst.Validation.CompositionSelectedInitialRestoration

/-! Retain a single chart, preglue and restored equation on an actual pair of fixed-index-zero moving comparison strips. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open MeasureTheory
open scoped ENNReal
open JainFirst.Private.OriginalCompositionHeldSingleRestoration
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Validation.CompositionHeldInput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)


local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes


local notation "RoundTrack" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "Jlow" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance compositionRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionRetainedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)
local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
set_option quotPrecheck false
local notation "High" => (upperBrane edge hR s).support
local notation "S₀" => JainFirst.Floer.closedStrip
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local notation "Problem" d:max c:max T:max => translatedData (K d).family (K (!d)).family
  (a d) (a (!d)) T c
local notation "Middle" j:max => sphereCoords ((j).1.val chordStart)
local notation "Left" j:max => (j).2.2.2.1.val.map
local notation "Right" j:max => (j).2.2.2.2.val.map

local instance compositionRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


/-- The state and target spaces are the completed spaces of the full
relative datum at the held weight. -/
abbrev MovingEquation (d : Bool) (c : Λ × Λ) (j : Pairs d) (Y : ℝ → C(Square,Target))
    (A : FixedCoefficients incl F) (T : ℝ) :=
  FramedSectionAt (Problem d c T) δ ((RoundTrack d) T) (fun _ ↦ High)
    (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB d T q))
    (fun _ ↦ upperBrane edge hR s) j.2.2.1.val j.2.1.val A (Y T)

/-- A family chosen on the literal members of the retained finite carrier.
The fixed-axis transports, coefficient readout and all the equations belong
to that one family. -/
structure MovingFrames (d : Bool) (c : Λ × Λ) (j : Pairs d) where
  preglue : ℝ → C(Square,Target)
  splice : LiteralSplice hQ W s p b K a d j.1 j.2.1 j.2.2.1
    j.2.2.2.1.val j.2.2.2.2.val preglue
  left : ∀ i : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC (Left j)) i)
  right : ∀ i : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC (Right j)) i)
  left_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC (Left j)) i)
    (left i).matrix
  right_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC (Right j)) i)
    (right i).matrix
  matrix : ℝ → C(Square,J → M3)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  coefficients : FixedCoefficients incl F
  readout : CompositionReadoutWitness WB coefficients
  start : ℝ
  start_ge : 3 ≤ start
  raw : ∀ T, start ≤ T →
    RawLaws left right (Middle j) (fun r ↦ sphereCoordsC (preglue r)) T (matrix T)
  matrix_bound : ∀ T, start ≤ T → ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap (matrix T)) S₀ z‖ ≤ bound
  equation : ∀ T, start ≤ T → MovingEquation hQ W s p b K a δ d c j preglue coefficients T
  features : ∀ T (h : start ≤ T), ∀ z ∈ S₀, stripMap (equation T h).features z =
    augmentedFeatureAt d T (actualSpliceBase WB d T (preglue T) (Middle j) (matrix T)) z
  clock : ∀ T (h : start ≤ T), ∀ z ∈ S₀, (stripMap (equation T h).features z).2.2.1 =
    sectionGaugeClock d 0 T (stripParameter z.1, chordParameter z.2)
  tube : ∀ T (h : start ≤ T), ∀ z ∈ S₀, ∀ w ∈ ball (0 : Fibre) coefficients.radius,
    planarGaugeAmbientMotion WB (sectionGaugeClock d 0 T (stripParameter z.1, chordParameter z.2))
      (readout.baseReadout ((stripMap (equation T h).features z).2.2.2,w)) =
        incl ((equation T h).tube.tube (z,w))
  exterior : ∀ T, start ≤ T → ∀ z ∈ JainFirst.Floer.openStrip, z.1 ∉ Icc (-T) (T+1) →
    continuationNativeResidual (Problem d c T) (preglue T) z = 0

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
