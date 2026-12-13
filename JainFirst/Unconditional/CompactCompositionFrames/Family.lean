module

public import JainFirst.Unconditional.CompactCompositionFrames.Retained
public import JainFirst.Unconditional.CompactCompositionFrames.Sections
public import JainFirst.Unconditional.CompactCompositionFrames.Pieces
public import JainFirst.Unconditional.CompactCompositionFrames.Trace
public import JainFirst.Unconditional.CompactCompositionError.Rigid

/-! A family on the same completed source and target as the selected compact comparison. The radius, coefficient maps, two transports and derivative bounds are fixed before the choice of length. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionFrames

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

local instance compactFamilyFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactFamilyDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactFamilyDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactFamilyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


variable {R : RoundTrip E} (p : R.Matched) (δ : ℝ)

/-- The equation on the physical compactified strip. -/
abbrev Restored (A : FixedCoefficients J Feature) (T : ℝ) :=
  FramedSectionAt (R.datum T) δ (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)
    p.input.val p.output.val A (p.preglue T)

/-- A frame at a specified length. Its centre, boundary planes, clock and physical
residual are those of the selected relative family. -/
structure AtLength (F : AmbientFlow p.chart)
    (U : Transports p.chart p.left.map p.right.map)
    (A : FixedCoefficients J Feature) (Bp Bf T : ℝ) where
  good : Good p.chart p.left.map p.right.map T
  map_bound : ∀ z ∈ S₀, ‖fderivWithin ℝ (J ∘ stripMap (p.preglue T)) S₀ z‖ ≤ Bp
  frame : CobordismFixedBoundaryAmbientFrame J (p.preglue T)
  frame_eq : Follows p.chart F p.left.map p.right.map U T frame
  frame_bound : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap frame.matrix) S₀ z‖ ≤ Bf
  clock : C(Square,ℝ × ℝ)
  clock_eq : stripMap clock = clocks T
  sectionAt : Restored p δ A T
  features_eq : sectionAt.features =
    clock.prodMk (cobordismFixedBoundaryFeature J (p.preglue T) frame.matrix)

/-- The coefficients are shared by all lengths of this matched pair. -/
structure Family where
  flow : AmbientFlow p.chart
  transports : Transports p.chart p.left.map p.right.map
  coefficients : FixedCoefficients J Feature
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  featureSet_flow : ∀ f ∈ coefficients.featureSet,
    f.2 ∈ flow.features (p.chord.val chordStart)
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f,0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f,0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2
  mapBound : ℝ
  mapBound_nonneg : 0 ≤ mapBound
  frameBound : ℝ
  frameBound_nonneg : 0 ≤ frameBound
  start : ℝ
  start_ge : 4 ≤ start
  atLength : ∀ T, start ≤ T →
    AtLength p δ flow transports coefficients mapBound frameBound T

end JainFirst.Unconditional.CompactCompositionFrames
