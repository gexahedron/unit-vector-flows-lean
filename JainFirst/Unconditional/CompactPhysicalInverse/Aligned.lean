module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.CompactPhysicalInverse.Slice
public import JainFirst.Unconditional.CompactPhysicalInverse.Tube
import all JainFirst.Floer.StripDomain

/-! Physical phases for both types of breaking on the coupled compact family. -/

@[expose] public noncomputable section

open JainFirst.Native.StripAnalysis
open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalInverse
open JainFirst.Unconditional.CompactPhysicalCollar
  ContinuationPhysicalPhase FixedContinuationInverse
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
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
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

open StageGluing.Frames.Transport ContinuationEquationContinuity CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Unconditional.ContinuationCoherentCorrections

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
set_option synthInstance.maxSize 2000

local notation "RegularAt" T:max => ∀ a : Ici (BreakingFrameFamily.start T),
  ∃ G : ContinuousWeightedSourceGaugeFamily
    (fun R : Ici (BreakingFrameFamily.start T) ↦
      (BreakingFrameFamily.frames T R R.property).planes) a,
    ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1
      (fun R : Ici (BreakingFrameFamily.start T) ↦ BreakingFrameFamily.frames T R R.property) G hδ

theorem negative_aligned_phase {input : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCollar lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hu : u.Nonstationary)
    (hc : RegularAt T.toBreakingFrameFamily) :
    ∃ p : SliceAt u T.toBreakingFrameFamily false hδ,
      AlignedSlice (side := false) (T := T.toBreakingFrameFamily) p := by
  refine aligned_physical T.toBreakingFrameFamily u hu false hδ ?_
    (negative_centre T) (negative_tube T)
  intro a
  obtain ⟨G,hG⟩ := hc a
  obtain ⟨ρ,hρ,U,hU,ha,hmap,_,_,hnative⟩ := (hG hδ).2.2
  exact ⟨G,ρ,hρ,U,hU,ha,hmap,hnative⟩

theorem positive_aligned_phase {output : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCollar lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hu : u.Nonstationary)
    (hc : RegularAt T.toBreakingFrameFamily) :
    ∃ p : SliceAt u T.toBreakingFrameFamily true hδ,
      AlignedSlice (side := true) (T := T.toBreakingFrameFamily) p := by
  refine aligned_physical T.toBreakingFrameFamily u hu true hδ ?_
    (positive_centre T) (positive_tube T)
  intro a
  obtain ⟨G,hG⟩ := hc a
  obtain ⟨ρ,hρ,U,hU,ha,hmap,_,_,hnative⟩ := (hG hδ).2.2
  exact ⟨G,ρ,hρ,U,hU,ha,hmap,hnative⟩


end JainFirst.Unconditional.CompactPhysicalInverse
