module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Branes
import all JainFirst.Floer.StripDomain

/-! The completed compact equation is continuous for every pair of original nondegenerate ends, including coupled Hamiltonians. -/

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

open ContinuationEquationContinuity JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => Target
local notation "IM" => Iₛ

def ContinuousCollars
    (K : Floer.ContinuationData σ) (lower upper : ChordInterval → Set Target)
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target)
    (δ : ℝ) (Pm Pp : StripData σ) (L₀m L₁m L₀p L₁p : Set Target)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval,Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ∃ T : NegativeCollar lowerBrane upperBrane δ (Cm x) w u,
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ) ∧
  (∀ (output : C(ChordInterval,Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ∃ T : PositiveCollar lowerBrane upperBrane δ (Cp x) w u,
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ)

theorem continuous_physical_collars {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) {L₀ L₁ : Set M} {A : StripData σ} (frame : NondegenerateEnd A L₀ L₁)
    (endM : NondegenerateEnd Pm L₀ L₁) (endP : NondegenerateEnd Pp L₀ L₁)
    (hLev : ContinuationChordEnds.LimitLevelsComplete (K.family.data b) (fun _ ↦ L₀)
      (fun _ ↦ L₁) Pm Pp L₀ L₁ L₀ L₁)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousCollars (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ frame.low)
      (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp := by
  have := frame.low_boundaryless
  have := frame.high_boundaryless
  have := frame.low_manifold
  have := frame.high_manifold
  refine ⟨fun input x y w u ↦ ?_,fun output x y w u ↦ ?_⟩
  · obtain ⟨T,hT⟩ := negative_branes frame.low frame.high
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (negativeExactCollar_of_fixed (K.family.exact_negative b)) (Cm x) w u endM
      (exists_kStrip_firstJet_bound K b endM endP hLev w) hδ
    refine ⟨T,fun a ↦ ?_⟩
    obtain ⟨G,hG⟩ := hT a
    exact ⟨G,fun _ ↦ hG⟩
  · obtain ⟨T,hT⟩ := positive_branes frame.low frame.high
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (positiveExactCollar_of_fixed (K.family.exact_positive b)) (Cp x) w u endP
      (exists_kStrip_firstJet_bound K b endM endP hLev w) hδ
    refine ⟨T,fun a ↦ ?_⟩
    obtain ⟨G,hG⟩ := hT a
    exact ⟨G,fun _ ↦ hG⟩


end JainFirst.Unconditional.CompactPhysicalCollar
