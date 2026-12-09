module

public import JainFirst.Unconditional.ContinuationCoherentClass.Choices
public import JainFirst.Unconditional.ContinuationJets.CentralRecovery

/-!
# The same literal native recovery at the common admitted neck

These consumers instantiate the already established original class predicate
with the native strip from the smooth-recovery, pointwise-equation and
finite-energy predecessors, all on the same literal tube map. They preserve
the original state and admission proof and make no new correction choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels
  ContinuationJets ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Equation

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The original pointwise equation of the literal recovered map, with
its original continuation datum. This is precisely the equation accepted
by the existing nativeRecovery constructor. -/
def RecoveryEquation (K : ContinuationData form)
    (g : C(ChordInterval × ChordInterval, M)) : Prop :=
  ∀ z ∈ openStrip,
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap g) z (1, 0) +
      K.complexStructure.tangentEndomorphism (z, stripMap g z)
        (continuationTimeDerivative K g z) = 0

end Equation

section Compact

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

attribute [local instance] compactFramesJetProper

variable {K : ContinuationData form} {Pm Pp : StripData form}
  {L₀ L₁ : Set M} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}

/-- The exact negative coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem CompactBreakingClassAt.negative_nativeRecovery
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (q : NegativeBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pm L₀ L₁) (R : ℝ)
    (h : CompactBreakingClassAt T (Sum.inl q) R) :
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := I) (fun _ ↦ L₀) (fun _ ↦ L₁)
          q.input q.output.val ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (nativeRecovery hRecovery hEquation hEnergy).polygonClass =
          q.autonomous.toContinuation.polygonClass + q.continuation.polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery hRecovery hEquation hEnergy) rfl

/-- The exact positive coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem CompactBreakingClassAt.positive_nativeRecovery
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (q : PositiveBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pp L₀ L₁) (R : ℝ)
    (h : CompactBreakingClassAt T (Sum.inr q) R) :
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := I) (fun _ ↦ L₀) (fun _ ↦ L₁)
          q.input.val q.output ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (nativeRecovery hRecovery hEquation hEnergy).polygonClass =
          q.continuation.polygonClass + q.autonomous.toContinuation.polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery hRecovery hEquation hEnergy) rfl

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] movingFramesFeatureBaseNormedGroup movingFramesFeatureBaseNormedSpace
  movingFramesFeatureNormedSpace movingFramesFeatureDerivativeNormedSpace
  movingFramesJetNormedSpace movingFramesJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm IM Target} {K : ContinuationData form}
  {lower : ChordInterval → Set Target} {High Low Lm Lp : Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
  {δ : ℝ} {Pm Pp : StripData form}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord Pm Lm High, ChordFlowCoordinates Pm Lm High x.val Xm}
  {Cp : ∀ x : HamiltonianChord Pp Lp High, ChordFlowCoordinates Pp Lp High x.val Xp}

/-- The exact negative coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem MovingBreakingClassAt.negative_nativeRecovery
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low)
    (q : NegativeBreakingChoice K lower (fun _ ↦ High) Pm Lm High) (R : ℝ)
    (h : MovingBreakingClassAt T hLm hLp hLo (Sum.inl q) R) :
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := IM) lower (fun _ ↦ High)
          q.input q.output.val ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (coefficientView hLo (nativeRecovery hRecovery hEquation hEnergy)).polygonClass =
          (coefficientView (fun _ ↦ hLm) q.autonomous.toContinuation).polygonClass +
          (coefficientView hLo q.continuation).polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery hRecovery hEquation hEnergy) rfl

/-- The exact positive coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem MovingBreakingClassAt.positive_nativeRecovery
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low)
    (q : PositiveBreakingChoice K lower (fun _ ↦ High) Pp Lp High) (R : ℝ)
    (h : MovingBreakingClassAt T hLm hLp hLo (Sum.inr q) R) :
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := IM) lower (fun _ ↦ High)
          q.input.val q.output ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (coefficientView hLo (nativeRecovery hRecovery hEquation hEnergy)).polygonClass =
          (coefficientView hLo q.continuation).polygonClass +
          (coefficientView (fun _ ↦ hLp) q.autonomous.toContinuation).polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery hRecovery hEquation hEnergy) rfl

end Moving

end JainFirst.Unconditional.ContinuationCoherentClass
