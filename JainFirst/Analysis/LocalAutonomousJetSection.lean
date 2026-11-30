module

public import JainFirst.Analysis.BoundedLocalComposition
public import JainFirst.Analysis.AutonomousJetSection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Completed nonlinear sections in an actual coordinate neighbourhood

Only smoothness on the coordinate ball is required. The section uses the real
value and derivative readers, is smooth on their open admissible region, and
has the actual constant principal derivative at the origin.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {α V X : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

variable (R : X →L[ℝ] (α →ᵇ V)) (Ds Dt : X →L[ℝ] Lp V p μ)
  (G : V → V →L[ℝ] V) (r : ℝ) (hG : ContinuousOn G (ball 0 r))

/-- The section on the completion, using a coefficient defined in a local chart. -/
def localAutonomousJetSection (x : X) : Lp V p μ :=
  Ds x + Lp.operatorMultiplication p
    (BoundedContinuousFunction.toLpTop μ ℝ (boundedLocalComposition G r hG (R x))) (Dt x)

/-- Exact almost-everywhere expression on the admissible region. -/
theorem localAutonomousJetSection_ae (x : X) (hx : ‖R x‖ < r) :
    localAutonomousJetSection R Ds Dt G r hG x =ᵐ[μ]
      fun z ↦ Ds x z + G (R x z) (Dt x z) := by
  filter_upwards [Lp.coeFn_add (Ds x)
    (Lp.operatorMultiplication p
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedLocalComposition G r hG (R x))) (Dt x)),
    Lp.operatorMultiplication_ae
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedLocalComposition G r hG (R x))) (Dt x),
    BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ)
      (boundedLocalComposition G r hG (R x))] with z hsum hmul hcoeff
  change (Ds x + _ : Lp V p μ) z = _
  rw [hsum, Pi.add_apply, hmul, hcoeff, boundedLocalComposition_apply G r hG hx]

@[simp]
theorem localAutonomousJetSection_zero : localAutonomousJetSection R Ds Dt G r hG 0 = 0 := by
  simp [localAutonomousJetSection]

variable {G r}

/-- All-order smoothness on the actual open coordinate region. -/
theorem contDiffOn_localAutonomousJetSection (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    ContDiffOn ℝ ∞ (localAutonomousJetSection R Ds Dt G r hG.continuousOn)
      (R ⁻¹' ball 0 r) := by
  have hcoeff : ContDiffOn ℝ ∞
      (fun x : X ↦ BoundedContinuousFunction.toLpTop μ ℝ
        (boundedLocalComposition G r hG.continuousOn (R x))) (R ⁻¹' ball 0 r) :=
    (BoundedContinuousFunction.toLpTop (E := V →L[ℝ] V) μ ℝ).contDiff.comp_contDiffOn
    ((contDiffOn_boundedLocalComposition hG).comp
      (R.contDiff.contDiffOn : ContDiffOn ℝ ∞ R (R ⁻¹' ball 0 r))
      (fun _ hx ↦ hx))
  exact Ds.contDiff.contDiffOn.add
    (((Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) (E := V) (F := V) p).contDiff.comp_contDiffOn
      hcoeff).clm_apply Dt.contDiff.contDiffOn)

/-- The genuine derivative at zero is the coefficient at zero applied to the
second raw derivative, plus the first raw derivative. -/
theorem hasFDerivAt_localAutonomousJetSection_zero
    (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    HasFDerivAt (localAutonomousJetSection R Ds Dt G r hG.continuousOn)
      (Ds + ((G 0).compLpL p μ).comp Dt) 0 := by
  let A : X → Lp V p μ →L[ℝ] Lp V p μ := fun x ↦
    Lp.operatorMultiplication p
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedLocalComposition G r hG.continuousOn (R x)))
  have hA : ContDiffOn ℝ ∞ A (R ⁻¹' ball 0 r) :=
    (Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) (E := V) (F := V) p).contDiff.comp_contDiffOn
      ((BoundedContinuousFunction.toLpTop (E := V →L[ℝ] V) μ ℝ).contDiff.comp_contDiffOn
        ((contDiffOn_boundedLocalComposition hG).comp R.contDiff.contDiffOn
          (fun _ hx ↦ hx)))
  have hA0 : DifferentiableAt ℝ A 0 :=
    (hA.contDiffAt ((isOpen_ball.preimage R.continuous).mem_nhds (by simp [hr]))).differentiableAt
      (by simp)
  have hzero : A 0 = (G 0).compLpL p μ := by
    apply Lp.operatorMultiplication_of_ae_eq_const
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ)
      (boundedLocalComposition G r hG.continuousOn (R 0))] with z hz
    rw [boundedLocalComposition_apply G r hG.continuousOn (by simpa using hr)] at hz
    simpa using hz
  have h := (Ds.hasFDerivAt (x := (0 : X))).add
    (hA0.hasFDerivAt.clm_apply (Dt.hasFDerivAt (x := (0 : X))))
  change HasFDerivAt (fun x : X ↦ Ds x + A x (Dt x)) _ 0
  convert h using 1
  simp only [map_zero, add_zero, hzero]

end JainFirst.Analysis
