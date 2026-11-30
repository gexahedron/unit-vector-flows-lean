module

public import JainFirst.Floer.V4.PairExistence.StationaryTubeResidual
public import JainFirst.Native.StripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Native.StripNonlinearSection
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# The completed stationary section is the geometric strip equation

The coefficient is the actual almost complex structure in the chart, evaluated
at the actual unweighted values. Its smooth core values agree almost everywhere
with the weighted geometric residual in the tube's own frame.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.StripValueTube

open Floer Floer.V4 Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4

variable (T : StripValueTube I (M := M) δ planes)
  (J : SmoothAlmostComplexStructure I M)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
  (hball : closedBall (0 : E) T.radius ⊆ ψ.target)

include hball in
omit [ProperSpace E] in
/-- The literal smooth chart coefficient on the admissible ball. -/
theorem stationary_coefficient_smooth :
    ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) (ball 0 T.radius) :=
  (contDiffOn_partialChartStructure J ψ).mono (ball_subset_closedBall.trans hball)

/-- The completed nonlinear section in the tube's original weighted norm. -/
def stationarySection : W → StripLp (E := E) 4 :=
  stripNonlinearSection δ planes 4 T.fullBoundedValue
    (J.chartPushforward ψ.toOpenPartialHomeomorph) T.radius
    (T.stationary_coefficient_smooth J ψ hball).continuousOn

theorem stationarySection_smooth :
    ContDiffOn ℝ ∞ (T.stationarySection J ψ hball) T.region := by
  rw [T.region_eq_fullBoundedValue_preimage]
  exact contDiffOn_stripNonlinearSection δ planes 4 T.fullBoundedValue
    (T.stationary_coefficient_smooth J ψ hball)

@[simp]
theorem stationarySection_zero : T.stationarySection J ψ hball 0 = 0 :=
  stripNonlinearSection_zero δ planes 4 T.fullBoundedValue
    (J.chartPushforward ψ.toOpenPartialHomeomorph) T.radius
    (T.stationary_coefficient_smooth J ψ hball).continuousOn

/-- The actual derivative at zero is the native principal operator. -/
theorem stationarySection_hasFDerivAt_zero :
    HasFDerivAt (T.stationarySection J ψ hball)
      (stripConstantPrincipal (J.chartPushforward ψ.toOpenPartialHomeomorph 0)
        δ planes 4) 0 :=
  hasFDerivAt_stripNonlinearSection_zero δ planes 4 T.fullBoundedValue T.radius_pos
    (T.stationary_coefficient_smooth J ψ hball)

variable
  (hT : ∀ q : ℝ × E, T.tube q = ψ.symm q.2)
  (hF : ∀ τ : ℝ, ∀ (q : E) (hq : q ∈ ball (0 : E) T.radius),
    (T.tube_frame τ q hq : E ≃L[ℝ] E) =
      partialChartFrame ψ (ψ.symm q)
        (ψ.toPartialEquiv.map_target (hball (ball_subset_closedBall hq))))

include hT hF in
/-- On the dense smooth core, the section is exactly the original geometric
residual for an autonomous almost complex structure and zero Hamiltonian. -/
theorem stationarySection_ae_residual {form : SmoothTwoForm I M} (A : PairData (form := form))
    (hH : ∀ τ x, A.hamiltonian (τ, x) = 0)
    (hJ : ∀ τ x v, A.complexStructure.tangentEndomorphism (τ, x) v = J.toEndomorphism x v)
    {b : W} (hb : b ∈ T.core) :
    (T.stationarySection J ψ hball b : ℝ × ℝ → E) =ᵐ[volume.restrict openStrip]
      fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual A (T.map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  have hread : ∀ w ∈ closedStrip, T.fullBoundedValue b w = ξ w :=
    fun _ hw ↦ T.fullBoundedValue_smooth ξ b hξ hjet hw
  have hnorm : ‖T.fullBoundedValue b‖ < T.radius := by
    rw [T.norm_fullBoundedValue]
    exact hb.1
  have hsec := stripNonlinearSection_smoothCore δ planes 4 T.fullBoundedValue
    (J.chartPushforward ψ.toOpenPartialHomeomorph) T.radius
    (T.stationary_coefficient_smooth J ψ hball).continuousOn ξ b hnorm hread hjet
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [hsec, ae_restrict_mem hopen] with w hw hmem
  refine hw.trans (congrArg (Real.exp (δ * |w.1|) • ·) ?_)
  have hres := T.stationary_frame_residual ψ hball hT hF J hb ξ hξ hjet hmem
  rw [stripResidual, stripTimeDerivative,
    show (fun x ↦ A.hamiltonian (w.2, x)) = fun _ ↦ 0 from funext (hH w.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero, hJ]
  exact hres.symm

end JainFirst.NativeInterface.V2.StripValueTube
