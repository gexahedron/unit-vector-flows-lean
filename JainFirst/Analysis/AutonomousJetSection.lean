module

public import JainFirst.Analysis.BoundedSmoothComposition
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth autonomous sections on completed first-order jets

The value reader and the two derivative readers are bounded linear maps. A smooth
coefficient is evaluated on the actual continuous values and multiplies the
second derivative in `Lᵖ`. This gives the nonlinear section and its genuine
derivative at zero in the supplied completed norm.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {α V X : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

variable (R : X →L[ℝ] (α →ᵇ V)) (Ds Dt : X →L[ℝ] Lp V p μ)
  (G : V → V →L[ℝ] V) (hG : Continuous G)

/-- The completed section with pointwise expression `x_s + G(R x) x_t`. -/
def autonomousJetSection (x : X) : Lp V p μ :=
  Ds x + Lp.operatorMultiplication p
    (BoundedContinuousFunction.toLpTop μ ℝ (boundedComposition G hG (R x))) (Dt x)

/-- The definition reads the actual weak derivative classes almost everywhere. -/
theorem autonomousJetSection_ae (x : X) :
    autonomousJetSection R Ds Dt G hG x =ᵐ[μ]
      fun z ↦ Ds x z + G (R x z) (Dt x z) := by
  filter_upwards [Lp.coeFn_add (Ds x)
    (Lp.operatorMultiplication p
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedComposition G hG (R x))) (Dt x)),
    Lp.operatorMultiplication_ae
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedComposition G hG (R x))) (Dt x),
    BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ)
      (boundedComposition G hG (R x))] with z hsum hmul hcoeff
  change (Ds x + _ : Lp V p μ) z = _
  rw [hsum, Pi.add_apply, hmul, hcoeff, boundedComposition_apply]

@[simp]
theorem autonomousJetSection_zero : autonomousJetSection R Ds Dt G hG 0 = 0 := by
  simp [autonomousJetSection]

variable {G}

/-- All orders of Banach smoothness follow from finite-dimensional smoothness
of the coefficient and bounded bilinear multiplication in `Lᵖ`. -/
theorem contDiff_autonomousJetSection (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (autonomousJetSection R Ds Dt G hG.continuous) := by
  have hcoeff := (BoundedContinuousFunction.toLpTop μ ℝ).contDiff.comp
    ((contDiff_boundedComposition hG).comp R.contDiff)
  exact Ds.contDiff.add (((Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ)
    (E := V) (F := V) p).contDiff.comp hcoeff).clm_apply
    Dt.contDiff)

/-- At the zero section, the coefficient variation multiplies a zero transverse
derivative, leaving exactly the constant principal operator. -/
theorem hasFDerivAt_autonomousJetSection_zero (hG : ContDiff ℝ ∞ G) :
    HasFDerivAt (autonomousJetSection R Ds Dt G hG.continuous)
      (Ds + ((G 0).compLpL p μ).comp Dt) 0 := by
  let A : X → Lp V p μ →L[ℝ] Lp V p μ := fun x ↦
    Lp.operatorMultiplication p
      (BoundedContinuousFunction.toLpTop μ ℝ (boundedComposition G hG.continuous (R x)))
  have hA : ContDiff ℝ ∞ A :=
    (Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) (E := V) (F := V) p).contDiff.comp
      ((BoundedContinuousFunction.toLpTop (E := V →L[ℝ] V) μ ℝ).contDiff.comp
        ((contDiff_boundedComposition hG).comp R.contDiff))
  have hzero : A 0 = (G 0).compLpL p μ := by
    apply Lp.operatorMultiplication_of_ae_eq_const
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ)
      (boundedComposition G hG.continuous (R 0))] with z hz
    simpa using hz
  have h := (Ds.hasFDerivAt (x := (0 : X))).add
    (((hA.differentiable (by simp)).differentiableAt.hasFDerivAt).clm_apply
      (Dt.hasFDerivAt (x := (0 : X))))
  change HasFDerivAt (fun x : X ↦ Ds x + A x (Dt x)) _ 0
  convert h using 1
  simp only [map_zero, add_zero, hzero]

end JainFirst.Analysis
