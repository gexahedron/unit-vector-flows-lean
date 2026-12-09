module

public import JainFirst.Unconditional.ContinuationCoherentClass.Choices
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled

/-!
# Original moving breaking classes in the installed coefficient module

For the same selected moving family and the same admitted neck, transport
the proved native coefficient class to its exact existing common-label
presentation. The recovery, correction state, frame, original components
and complete endpoint paths are unchanged. This adapter does not increase
the neck or select another class or representative.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] movingFramesFeatureBaseNormedGroup movingFramesFeatureBaseNormedSpace
  movingFramesFeatureNormedSpace movingFramesFeatureDerivativeNormedSpace
  movingFramesJetNormedSpace movingFramesJetProper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "CI" => ChordInterval
local notation "Target" => CylindricalTarget edge
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => (CylindricalGraphBraneAttachment.upperBrane edge hr s).support
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward
local notation "hLow" => selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward

variable {A : StripData Form}
  (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {δ : ℝ} {lowerBrane upperBrane : CI → BraneData IM Target}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord A (Track chordStart) High,
    ChordFlowCoordinates A (Track chordStart) High x.val Xm}
  {Cp : ∀ x : HamiltonianChord A (Track chordFinish) High,
    ChordFlowCoordinates A (Track chordFinish) High x.val Xp}

/-- The literal native recovery and its original matched pair have the
class sum in the already installed common-label module at this same neck.
The original admission proof is part of the assertion. -/
def SelectedMovingInstalledBreakingClassAt
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp) :
    MovingBreakingChoice T → ℝ → Prop
  | Sum.inl q, R =>
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip (Kf.family.data c) Track (fun _ ↦ High) q.input q.output.val,
        g.map = (t.frames R hR).tube.map b →
          installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow g) =
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView (fun _ ↦ hLow chordStart) q.autonomous.toContinuation) +
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow q.continuation)
  | Sum.inr q, R =>
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip (Kf.family.data c) Track (fun _ ↦ High) q.input.val q.output,
        g.map = (t.frames R hR).tube.map b →
          installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow g) =
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow q.continuation) +
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView (fun _ ↦ hLow chordFinish) q.autonomous.toContinuation)

/-- Exact label-presentation transport preserves the original admitted
neck, component order and complete paths. No new tail is selected. -/
theorem selectedMovingInstalledBreakingClassAt
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp)
    (q : MovingBreakingChoice T) (R : ℝ)
    (h : MovingBreakingClassAt T (hLow chordStart) (hLow chordFinish) hLow q R) :
    SelectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R := by
  cases q with
  | inl q =>
    obtain ⟨hR, hClass⟩ := h
    refine ⟨hR, ?_⟩
    intro b hb g hg
    exact installedMovingCoefficientClass_add_of_original_add G edge hRef upper hUpper hr s a
      (coefficientView hLow g)
      (coefficientView (fun _ ↦ hLow chordStart) q.autonomous.toContinuation)
      (coefficientView hLow q.continuation) (hClass b hb g hg)
  | inr q =>
    obtain ⟨hR, hClass⟩ := h
    refine ⟨hR, ?_⟩
    intro b hb g hg
    exact installedMovingCoefficientClass_add_of_original_add G edge hRef upper hUpper hr s a
      (coefficientView hLow g) (coefficientView hLow q.continuation)
      (coefficientView (fun _ ↦ hLow chordFinish) q.autonomous.toContinuation)
      (hClass b hb g hg)

/-- The established selected moving class addition supplies an installed
class tail for every original chosen breaking, with no class premise. -/
theorem selectedMovingInstalledChoice_tail [ProperSpace Xm] [ProperSpace Xp]
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp)
    (q : MovingBreakingChoice T) :
    ∀ᶠ R : ℝ in atTop,
      SelectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R := by
  filter_upwards [(selectedMovingClassAddition G φ edge hRef upper hUpper hr W a s forward Kf c T).choice_tail q]
    with R hR
  exact selectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R hR

end JainFirst.Unconditional.ContinuationCoherentClass
