module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Native.StripAnalysis.ValueRepresentative
public import JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.StripAnalysis.Sobolev

/-!
# The actual weak equation of every completed strip zero

The tube reader is the genuine unweighted value of the completed jet. Its weak
derivative is the unweighted pair of derivative slots. Consequently every zero
of the completed nonlinear section solves the same geometric coordinate
equation weakly; no smooth-core representation is assumed for that zero.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)

/-- Every completed state has its actual unweighted value, almost everywhere. -/
theorem fullBoundedValue_ae (b : W) :
    (T.fullBoundedValue b : Point → E) =ᵐ[ν]
      fun z ↦ Real.exp (-δ * |z.1|) • (b.val z).1 :=
  boundedValue_ae_unweight δ planes T.fullBoundedValue
    (fun ξ v hξ hv _ hz ↦ T.fullBoundedValue_smooth ξ v hξ hv hz) b

/-- The weak derivative read from the original completed derivative slots. -/
def coordinateWeakDerivative (b : W) (z : Point) : Point →L[ℝ] E :=
  Real.exp (-δ * |z.1|) • jetDerivativeL (b.val z)

variable [ProperSpace E]

/-- The actual continuous coordinate representative has this weak derivative. -/
theorem fullBoundedValue_hasWeakFDeriv (hδ : 0 ≤ δ) (b : W) :
    HasWeakFDerivOn volume JainFirst.Native.StripAnalysis.stripInterior
      (T.fullBoundedValue b) (coordinateWeakDerivative b) :=
  (stripW1p_hasWeakFDeriv δ hδ planes 4 b).congr_ae (T.fullBoundedValue_ae b).symm

variable (background : BoundedContinuousFunction Point Z) (U : Set Z)
  (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- A zero of the completed section satisfies its actual nonlinear coordinate
equation almost everywhere, with the genuine weak derivative. -/
theorem spatialSection_zero_weakEquation
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (b : W) (hb : b ∈ T.region)
    (hsection : T.spatialSection background U hU G F hG hF b = 0) :
    ∀ᵐ z ∂ν,
      coordinateWeakDerivative b z (1, 0) +
        G (background z, T.fullBoundedValue b z) (coordinateWeakDerivative b z (0, 1)) +
        F (background z, T.fullBoundedValue b z) = 0 := by
  have hraw := stripSpatialSection_ae δ planes 4
    (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 T.radius) hG.continuousOn
    (T.spatialHadamard_smooth U hU F hF).continuousOn b
    (T.spatialFeatures_mem_domain background U hbackground hb)
  have hs : (T.spatialSection background U hU G F hG hF b : Point → E) =ᵐ[ν]
      fun _ ↦ 0 := by
    rw [hsection]
    exact Lp.coeFn_zero E 4 ν
  filter_upwards [hraw, hs, T.fullBoundedValue_ae b,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hsz hvalue hzin
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add] at hz
  have hclosed : z ∈ closedStrip := Ioo_subset_Icc_self hzin
  have hball : T.fullBoundedValue b z ∈ ball (0 : E) T.radius := T.value_ball hb _
  have hfactor := eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : E) T.radius)
    (mem_ball_self T.radius_pos) hF (hbackground (subset_closure (mem_range_self z)))
    hball (hzero z hclosed)
  have heq : (b.val z).2.1 + G (background z, T.fullBoundedValue b z) (b.val z).2.2 +
      fiberHadamardFactor F (background z, T.fullBoundedValue b z) (b.val z).1 = 0 :=
    hz.symm.trans hsz
  have hfactorWeighted : F (background z, T.fullBoundedValue b z) =
      Real.exp (-δ * |z.1|) •
        fiberHadamardFactor F (background z, T.fullBoundedValue b z) (b.val z).1 := by
    rw [hfactor]
    exact (congrArg (fiberHadamardFactor F (background z, T.fullBoundedValue b z))
      hvalue).trans (map_smul _ _ _)
  calc
    _ = Real.exp (-δ * |z.1|) •
        ((b.val z).2.1 + G (background z, T.fullBoundedValue b z) (b.val z).2.2 +
          fiberHadamardFactor F (background z, T.fullBoundedValue b z) (b.val z).1) := by
      rw [hfactorWeighted]
      simp only [coordinateWeakDerivative, smul_apply, jetDerivativeL_apply, one_smul,
        zero_smul, add_zero, zero_add, smul_add, map_smul]
    _ = 0 := by rw [heq, smul_zero]

end JainFirst.NativeInterface.V2.SpatialStripTube
