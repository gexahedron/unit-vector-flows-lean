module

public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingEquationContinuity
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible

/-!
# Continuous moving families in the original admissible type

Every matched negative and positive breaking has one original moving frame
family together with its whole-fibre base-readout law. At every base neck it
has a genuine original source-gauge family and the complete fixed-ball
native/C1 equation conclusion. The weight proof does not affect either
selection. Forgetting the added certificates recovers the original
admissible statement without changing a frame family.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW}

/-- Every original matched moving breaking admits one coherent family in
the same original admissible type, jointly retaining its whole-fibre
base-readout law and continuity of the original native map and full nonlinear
equation on one fixed ball near every base neck. -/
def MovingContinuousFramesOf (W : NativeCylindricalTestWindow hrW) (forward : Bool)
    {form : SmoothTwoForm IM Target}
    (K : ContinuationData form) (lower upper : ChordInterval → Set Target)
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target)
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set Target)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ∃ T : NegativeMovingFrames W forward lowerBrane upperBrane δ (Cm x) w u,
      FullFibreReadoutNatural T.baseReadout ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1
          (fun R : Ici T.start ↦ T.frames R R.property) G hδ) ∧
  (∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ∃ T : PositiveMovingFrames W forward lowerBrane upperBrane δ (Cp x) w u,
      FullFibreReadoutNatural T.baseReadout ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1
          (fun R : Ici T.start ↦ T.frames R R.property) G hδ)

/-- Forget the readout and continuity certificates without altering any original admissible witness. -/
theorem MovingContinuousFramesOf.toAdmissible {W : NativeCylindricalTestWindow hrW}
    {forward : Bool} {form : SmoothTwoForm IM Target}
    {K : ContinuationData form} {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
    {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set Target}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}
    (h : MovingContinuousFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) :
    MovingBreakingFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp := by
  constructor
  · intro input x y w u
    obtain ⟨T, -⟩ := h.1 input x y w u
    exact ⟨T⟩
  · intro output x y w u
    obtain ⟨T, -⟩ := h.2 output x y w u
    exact ⟨T⟩

end JainFirst.Unconditional.ContinuationEquationContinuity
