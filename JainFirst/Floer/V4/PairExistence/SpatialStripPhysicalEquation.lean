module

public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Native.BlockF2ClosedCore

/-! Every smooth completed zero solves the actual geometric strip equation. -/

public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

/-- Once boundary regularity supplies smoothness of the actual value, a zero
of the completed section satisfies the true Hamiltonian strip equation. -/
theorem spatialSection_zero_stripResidual_of_contDiffOn
    (T : SpatialStripTube I (M := M) δ planes) (A : PairData (form := form))
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hδ : 0 ≤ δ) (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (hprincipal : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      G (background z, x) = T.pairPrincipalInFrame A z x)
    (hdisplacement : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      F (background z, x) = T.pairZerothResidualInFrame A z x)
    (b : StripW1p δ planes 4) (hb : b ∈ T.region)
    (hsection : T.spatialSection background U hU G F hG hF b = 0)
    (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip) :
    ∀ z ∈ openStrip, stripResidual A (T.map b) z = 0 := by
  have hcore := T.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ
  have hjet := T.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ
  have hξi : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have heq := T.spatialSection_zero_classicalEquation_of_contDiffOn background U hU G F hG hF
    hδ hbackground hzero b hb hsection hξi
  intro z hz
  apply (T.frame b z).injective
  rw [_root_.map_zero, T.frame_stripResidual_eq_featureCoefficients A background G F
    hprincipal hdisplacement hcore (T.fullBoundedValue b) hξ hjet hz,
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
  exact heq z hz

end JainFirst.NativeInterface.V2.SpatialStripTube
