module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Control
import all JainFirst.Floer.StripDomain

/-! Physical frames with fixed transports for a compact end whose Hamiltonian flow can couple different darts. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

variable {K : Floer.ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)

open StageGluing.Frames.Transport ContinuationEquationContinuity CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

structure NegativeCollar (lowerBrane upperBrane : ChordInterval → BraneData Iₛ Target)
    (δ : ℝ) (C : ChordFlowCoordinates P L₀ L₁ x.val V) {input : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) extends
    NegativeBreakingFrames incl Feature lowerBrane upperBrane δ C w u where
  flow : AmbientFlow C
  transports : Transports C u.map w.map
  valid : ∀ L, start ≤ L → validInput C u.map w.map transports (negativeBreakingPreglue C w u)
    (fun R ↦ -(R / 2)) L
  clock : C(Square,ℝ)
  clock_eq : stripMap clock = (fun z : Point ↦ continuationBoundedLength 1 z.1)
  frame : ∀ R, start ≤ R → Fr (negativeBreakingPreglue C w u R)
  follows : ∀ R (hR : start ≤ R), FollowsShift C flow u.map w.map transports R (R/2) (frame R hR)
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  natural : CompactReadoutNatural coefficients
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f,0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f,0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2
  features_eq : ∀ R (hR : start ≤ R), (frames R hR).features =
    clock.prodMk (cobordismFixedBoundaryFeature incl (negativeBreakingPreglue C w u R)
      (frame R hR).matrix)

structure PositiveCollar (lowerBrane upperBrane : ChordInterval → BraneData Iₛ Target)
    (δ : ℝ) (C : ChordFlowCoordinates P L₀ L₁ x.val V) {output : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) extends
    PositiveBreakingFrames incl Feature lowerBrane upperBrane δ C w u where
  flow : AmbientFlow C
  transports : Transports C w.map u.map
  valid : ∀ L, start ≤ L → validInput C w.map u.map transports (positiveBreakingPreglue C w u)
    (fun R ↦ R / 2) L
  clock : C(Square,ℝ)
  clock_eq : stripMap clock = (fun z : Point ↦ continuationBoundedLength 1 z.1)
  frame : ∀ R, start ≤ R → Fr (positiveBreakingPreglue C w u R)
  follows : ∀ R (hR : start ≤ R), FollowsShift C flow w.map u.map transports R (-(R/2)) (frame R hR)
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  natural : CompactReadoutNatural coefficients
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f,0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f,0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2
  features_eq : ∀ R (hR : start ≤ R), (frames R hR).features =
    clock.prodMk (cobordismFixedBoundaryFeature incl (positiveBreakingPreglue C w u R)
      (frame R hR).matrix)


end JainFirst.Unconditional.CompactPhysicalCollar
