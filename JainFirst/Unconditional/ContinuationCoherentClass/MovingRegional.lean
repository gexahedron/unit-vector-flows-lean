module

public import JainFirst.Unconditional.ContinuationCoherentClass.Regional
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass

/-!
# Original moving regional classes

The labelled homotopy of the actual preglue is composed with the radial
path in the supplied, unchanged weighted tube. A single tail per matched
breaking works for every regional state. Analytic lower tracks remain the
original ones, and their fixed coefficient-label inclusion is read only
when forming the signed class. Neither zeros nor decay estimates are
needed for this stronger regional statement.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {L₀ L₁ Low : Set M} {lower : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The negative whole-region class formula in the original coefficient
labels. The tail precedes all regional correction states. -/
def NegativeMovingClassAddition
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels Low L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
          (coefficientView hLo w).polygonClass

/-- The positive whole-region formula preserves the positive order of
the two original components and their full matched chord. -/
def PositiveMovingClassAddition
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels Low L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        (coefficientView hLo w).polygonClass +
          (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass

/-- Same-chart preglue sewing and the literal radial homotopy establish
negative class addition on the full original tube region. -/
theorem negativeMovingClassAddition [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A Low L₁)
    (hc₀ : IsClosed Low) (hc₁ : IsClosed L₁)
    (hcol : NegativeExactCollar K lower (fun _ ↦ L₁) P L₀ L₁)
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) :
    NegativeMovingClassAddition T hEnd hLo := by
  filter_upwards [eventually_negativeMovingPreglue_signedClass_add
    C w u hEnd hLo retr hc₀ hc₁ hcol] with R hClass
  intro hR b hb
  exact (negative_regional_signedClass_eq_preglue T R hR hLo
    (fun _ ↦ Subset.rfl) hb).trans (hClass (T.preglue_at.at_length R hR))

/-- The same construction for the positive original breaking family. -/
theorem positiveMovingClassAddition [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A Low L₁)
    (hc₀ : IsClosed Low) (hc₁ : IsClosed L₁)
    (hcol : PositiveExactCollar K lower (fun _ ↦ L₁) P L₀ L₁)
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) :
    PositiveMovingClassAddition T hEnd hLo := by
  filter_upwards [eventually_positiveMovingPreglue_signedClass_add
    C w u hEnd hLo retr hc₀ hc₁ hcol] with R hClass
  intro hR b hb
  exact (positive_regional_signedClass_eq_preglue T R hR hLo
    (fun _ ↦ Subset.rfl) hb).trans (hClass (T.preglue_at.at_length R hR))

/-- Read the whole-region result on any native recovery of precisely
that supplied state; only the original coefficient inclusion is applied. -/
theorem NegativeMovingClassAddition.native_class_add
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    {T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u}
    {hEnd : L₀ ⊆ Low} {hLo : ∀ s, lower s ⊆ Low}
    (h : NegativeMovingClassAddition T hEnd hLo) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ L₁) input y.val,
        g.map = (T.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
              (coefficientView hLo w).polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  rw [← hg] at he
  exact (coefficientView_class_readback hLo g).trans he

/-- Positive native recoveries retain their original complete endpoints
and variable lower track when their coefficient class is read. -/
theorem PositiveMovingClassAddition.native_class_add
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    {T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u}
    {hEnd : L₀ ⊆ Low} {hLo : ∀ s, lower s ⊆ Low}
    (h : PositiveMovingClassAddition T hEnd hLo) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ L₁) y.val output,
        g.map = (T.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView hLo w).polygonClass +
              (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  rw [← hg] at he
  exact (coefficientView_class_readback hLo g).trans he

end JainFirst.Unconditional.ContinuationCoherentClass
