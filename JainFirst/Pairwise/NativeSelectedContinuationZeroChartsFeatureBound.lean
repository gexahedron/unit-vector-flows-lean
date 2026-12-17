module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedRecovery
import all JainFirst.Native.BlockF2TraceBound

/-! A bounded exact background jet retained by the section producer directly
supplies the value-feature bound for energy and for the raw displacement
reader. No re-choice of frame or new analytic hypothesis is required. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The measured longitudinal background need only be bounded. The bound
is the second slot of the exact selected first-jet feature. -/
theorem continuation_feature_firstJet_bound
    (χ : Point → Z) (bg : Point →ᵇ (Z × (Point →L[ℝ] Z)))
    (hbg : ∀ z ∈ Floer.closedStrip, bg z = (χ z, fderivWithin ℝ χ Floer.closedStrip z)) :
    ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ ‖bg‖ := by
  intro z hz
  calc
    ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ ‖bg z‖ := by
      rw [hbg z hz, Prod.norm_def]
      exact le_max_right _ _
    _ ≤ ‖bg‖ := bg.norm_coe_le_norm z

/-- A fixed linear projection of the retained first-jet feature gives the
bound for the corresponding exact raw tube feature. -/
theorem continuation_projectedFeature_firstJet_bound
    (χ : Point → Z) (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (bg : Point →ᵇ (Z × (Point →L[ℝ] Z)))
    (hbg : ∀ z ∈ Floer.closedStrip, bg z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (p : Z →L[ℝ] V) :
    ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (p ∘ χ) Floer.closedStrip z‖ ≤ ‖p‖ * ‖bg‖ := by
  intro z hz
  have hd := p.hasFDerivAt.comp_hasFDerivWithinAt z
    ((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  rw [hd.fderivWithin (uniqueDiffOn_closedStrip z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (continuation_feature_firstJet_bound χ bg hbg z hz) (norm_nonneg _))

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
