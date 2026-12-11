module

public import JainFirst.Analysis.CompactRightInverseBound
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import Mathlib.Topology.Order.Compact

/-!
# Uniform right inverses on the original closed directional interval

The literal directional operator is affine in its slope on one fixed
weight-zero trace space. Pointwise right inverses therefore give a common
norm bound on the original closed interval. No new weight is selected.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => (Lp (E × E × E →L[ℝ] E) ∞ ν)

/-- Operator-norm continuity follows from the exact production affine
identity, with the symbol and trace planes fixed. -/
theorem continuous_stripJetOperator_directional_slope
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol) :
    Continuous (fun α : ℝ ↦ stripJetOperator 0 P p (stripDirectionalSymbol A α)) := by
  have hBase : Continuous (fun _ : ℝ ↦ stripJetOperator 0 P p A) :=
    continuous_const
  have hGrowing : Continuous (fun _ : ℝ ↦ stripGrowingValueL 0 P p) :=
    continuous_const
  have hSlope : Continuous (fun α : ℝ ↦ α • stripGrowingValueL 0 P p) :=
    continuous_id.smul hGrowing
  have hAffine : Continuous (fun α : ℝ ↦
      stripJetOperator 0 P p A - α • stripGrowingValueL 0 P p) := by
    let _ : IsTopologicalAddGroup
        (StripW1p 0 P p →L[ℝ] StripLp (E := E) p) :=
      ContinuousLinearMap.isTopologicalAddGroup
    simpa only [sub_eq_add_neg] using hBase.add hSlope.neg
  simpa only [stripJetOperator_directional_eq_sub] using hAffine

/-- One bound works at every slope in the unchanged interval, for the
literal directional operator on the same native completion and planes.
Only the already available pointwise right inverses are assumed. -/
theorem exists_uniform_stripDirectional_rightInverse [CompleteSpace E]
    (δ : ℝ) (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol)
    (hRight : ∀ α : ℝ, |α| ≤ δ →
      ∃ Q : StripLp (E := E) p →L[ℝ] StripW1p 0 P p,
        (stripJetOperator 0 P p (stripDirectionalSymbol A α)).comp Q =
          ContinuousLinearMap.id ℝ _) :
    ∃ M > (0 : ℝ), ∀ α : ℝ, |α| ≤ δ →
      ∃ Q : StripLp (E := E) p →L[ℝ] StripW1p 0 P p,
        (stripJetOperator 0 P p (stripDirectionalSymbol A α)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := JainFirst.Analysis.exists_uniform_rightInverse_on_compact
    (Icc (-δ) δ) isCompact_Icc
    (fun α : ℝ ↦ stripJetOperator 0 P p (stripDirectionalSymbol A α))
    (continuous_stripJetOperator_directional_slope P p A)
    (fun α hα ↦ hRight α (abs_le.mpr hα))
  exact ⟨M, hM, fun α hα ↦ hbound α (abs_le.mp hα)⟩

end JainFirst.Native.StripAnalysis
