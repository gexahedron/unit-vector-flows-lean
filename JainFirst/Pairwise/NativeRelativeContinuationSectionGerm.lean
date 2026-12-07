module

public import JainFirst.Native.SpatialRelativeSection

/-!
# A local tail condition for the literal relative parameter derivative

A neck parameter is unbounded, so one fixed compact interval need not contain
the supports of the whole family. At a given parameter, equality of the tail
coefficients in a neighbourhood suffices to remove the auxiliary cutoff from
the derivative. The section, weight, frame and parameter remain unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := E) 4

/-- Only the germ of the original parameter family must have frozen tails.
In particular, no common support for all neck lengths is assumed. -/
theorem spatialRelativeSection_parameter_at_center_uncut_of_eventuallyEq
    (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (rParam : Λ)
    (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (L : ℝ) (hbackground : background ∈ boundedCompositionDomain U)
    (hfreeze : ∀ z ∈ openStrip, L ≤ |z.1| →
      (fun param : Λ ↦ F (param, background z, 0)) =ᶠ[𝓝 rParam]
        (fun _ ↦ F (rParam, background z, 0))) :
    ∃ dParam : Λ →L[ℝ] Y,
      HasFDerivAt
        (fun param ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (0, param))
        dParam rParam ∧
      ∀ a : Λ, dParam a =ᵐ[ν] fun z ↦
        Real.exp (δ * |z.1|) •
          fderiv ℝ (fun param ↦ F (param, background z, 0)) rParam a := by
  obtain ⟨dParam, hd, he⟩ :=
    S.spatialRelativeSection_parameter_at_center background U hU rParam G F hG hF L hbackground
  refine ⟨dParam, hd, fun a ↦ ?_⟩
  filter_upwards [he a,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzS
  rw [hz]
  rcases le_total |z.1| L with h | h
  · rw [relativeWindowCutoff_eq_one h, mul_one]
  · have hzero :
        fderiv ℝ (fun param : Λ ↦ F (param, background z, 0)) rParam = 0 := by
      rw [(hfreeze z hzS h).fderiv_eq, fderiv_const_apply]
    rw [hzero]
    simp

end JainFirst.NativeInterface.V2.SpatialStripTube
