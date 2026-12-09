module

public import JainFirst.Pairwise.TrineSpatialGluingParameterReadout
public import JainFirst.Analysis.LocalHadamardFactor
public import JainFirst.Native.StripSpatialSection
import all JainFirst.Native.StripSpatialSection

/-! Smooth finite coefficients for the actual zero-state raw jet symbol. -/

public noncomputable section

open Metric Set
open scoped ContDiff

namespace JainFirst.Floer.V4

open JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient of the genuine center derivative is smooth on the
same finite feature domain and displacement ball as the original equation. -/
theorem contDiffOn_spatialGluingParameterLinearizationCoefficient
    (G : Z × V → V →L[ℝ] V) (F : Z × V → V)
    {U : Set Z} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r)) :
    ContDiffOn ℝ ∞ (spatialJetCoefficient G (fiberHadamardFactor F)) (U ×ˢ ball 0 r) := by
  have hB := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : V) r)
    (mem_ball_self hr) hF
  exact (contDiffOn_const.add (hG.clm_comp contDiffOn_const)).add
    (hB.clm_comp contDiffOn_const)

end JainFirst.Floer.V4
