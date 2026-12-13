module
public import JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactCompositionFrames.Trace

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! One tube radius and one pair of certified transports for each compact end breaking. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndFamilyFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactAtFamilyDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactAtFamilyDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactAtFamilyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactCompositionFrames (AmbientFlow Transports)
open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel D

variable {R : RoundTrip E} (m : NondegenerateEnd R.base R.lower R.upper)
  (e : Breaking R) (δ : ℝ)

/-- Keep the two fixed branes used in the common spectral weight throughout the trip. -/
abbrev Restored (A : FixedCoefficients J Feature) (L : ℝ) :=
  FramedSectionAt (R.datum e.length) δ (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)
    e.input.val e.output.val A (e.preglue m L)

structure AtLength (F : AmbientFlow (e.chart m))
    (U : Transports (e.chart m) e.left e.right)
    (A : FixedCoefficients J Feature) (ℓ : C(Square,ℝ)) (Bp Bf L : ℝ) where
  map_bound : ∀ z ∈ S₀, ‖fderivWithin ℝ (J ∘ stripMap (e.preglue m L)) S₀ z‖ ≤ Bp
  frame : CobordismFixedBoundaryAmbientFrame J (e.preglue m L)
  frame_eq : FollowsShift (e.chart m) F e.left e.right U L (e.translation L) frame
  frame_bound : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap frame.matrix) S₀ z‖ ≤ Bf
  sectionAt : Restored m e δ A L
  increment : Increment R e.length sectionAt.tube
  features_eq : sectionAt.features =
    ℓ.prodMk (cobordismFixedBoundaryFeature J (e.preglue m L) frame.matrix)

/-- All maps use the same ambient extension, transports, clock and natural readout.
The parameter increment varies in the physical equation on the very same tube. -/
structure Family where
  flow : AmbientFlow (e.chart m)
  transports : Transports (e.chart m) e.left e.right
  coefficients : FixedCoefficients J Feature
  clock : C(Square, ℝ)
  readout : Base × Fibre → Amb
  naturality : FullFibreReadoutNatural readout
  readout_eq : ∀ f v, coefficients.readout (f,v) = readout (f.2,v)
  clock_eq : stripMap clock = (fun z : Point ↦ continuationBoundedLength (|e.length| + 2) z.1)
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  featureSet_flow : ∀ f ∈ coefficients.featureSet, f.2 ∈ flow.features (e.chord.val chordStart)
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f,0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f,0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2
  mapBound : ℝ
  mapBound_nonneg : 0 ≤ mapBound
  frameBound : ℝ
  frameBound_nonneg : 0 ≤ frameBound
  start : ℝ
  start_ge : 4 ≤ start
  atLength : ∀ L, start ≤ L →
    AtLength m e δ flow transports coefficients clock mapBound frameBound L


end JainFirst.Unconditional.CompactEndFrames
