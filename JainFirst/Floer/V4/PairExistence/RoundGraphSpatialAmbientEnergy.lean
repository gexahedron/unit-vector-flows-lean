module

public import JainFirst.Analysis.CompactRangeDerivativeLp
public import JainFirst.Native.StripAnalysis.SquareIntegrable
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFeatureL2
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Square integrability of the actual displaced strip's ambient velocity

The same finite tube formula has bounded differential on its compact feature
and value ranges. Only the longitudinal feature derivative is used, together
with the true completed value derivative. No finite-energy hypothesis on the
displaced map enters this argument.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "Φ" => roundGraphSpatialAmbient G φ u

/-- Smooth completed states have a square-integrable actual ambient
longitudinal derivative whenever the true reference feature derivative does. -/
theorem memLp_roundGraphSpatialTube_ambient_longitudinal_two
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hδ : 0 < δ) (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4)
    (hb : b ∈ S.region)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ χ closedStrip w (1, 0)) 2 ν) :
    MemLp (fun w ↦ fderiv ℝ (sphereProductInclusion D ∘ stripMap (S.map b)) w (1, 0)) 2 ν := by
  let ξ : Point → Fibre := S.fullBoundedValue b
  let q : Point → Features × Fibre := fun w ↦ (χ w, ξ w)
  have ho : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hχ : ContDiffOn ℝ 1 χ openStrip :=
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).of_le (by simp)).mono
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hξi : ContDiffOn ℝ 1 ξ openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hχs' : MemLp (fun w ↦ fderiv ℝ χ w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hχs
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)]
  have hd : MemLp (fderiv ℝ ξ) 2 ν := by
    exact MemLp.ae_eq (S.coordinateWeakDerivative_ae_fderiv hδ.le b hξi)
      (memLp_unweightedStripDerivative_two hδ (roundGraphSpatialPlanes G φ u T) b)
  have hξs : MemLp (fun w ↦ fderiv ℝ ξ w (1, 0)) 2 ν := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ Fibre ((1, 0) : Point)).comp_memLp' hd
  have hqs : MemLp (fun w ↦ (fderiv ℝ χ w (1, 0), fderiv ℝ ξ w (1, 0))) 2 ν := by
    apply (hχs'.norm.add hξs.norm).of_le (hχs'.aestronglyMeasurable.prodMk hξs.aestronglyMeasurable)
    apply Eventually.of_forall
    intro w
    change max ‖fderiv ℝ χ w (1, 0)‖ ‖fderiv ℝ ξ w (1, 0)‖ ≤
      ‖‖fderiv ℝ χ w (1, 0)‖ + ‖fderiv ℝ ξ w (1, 0)‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hq : ContDiffOn ℝ 1 q openStrip := hχ.prodMk hξi
  have hqd : MemLp (fun w ↦ fderiv ℝ q w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hqs
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have hχd := (hχ.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hw)
    have hξd := (hξi.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hw)
    exact (DFunLike.congr_fun (hχd.hasFDerivAt.prodMk hξd.hasFDerivAt).fderiv (1, 0)).symm
  let K : Set (Features × Fibre) :=
    range (roundGraphSpatialFeatures G φ u T) ×ˢ closedBall 0 S.radius
  have hK : IsCompact K :=
    (isCompact_range (roundGraphSpatialFeatures G φ u T).continuous).prod (isCompact_closedBall 0 S.radius)
  have hqK : MapsTo q openStrip K := fun w _ ↦
    ⟨roundGraphSpatialFeatureMap_range_subset G φ u T (mem_range_self w),
      ball_subset_closedBall (S.value_ball hb (closedStripValuePoint w))⟩
  have hcomp := memLp_fderiv_comp_apply_of_compact_range Φ (contDiff_roundGraphSpatialAmbient G φ u)
    q openStrip ho hq K hK hqK (1, 0) 2 hqd
  have heq : EqOn (Φ ∘ q) (sphereProductInclusion D ∘ stripMap (S.map b)) closedStrip := by
    intro w hw
    change Φ (χ w, S.fullBoundedValue b w) = sphereProductInclusion D (stripMap (S.map b) w)
    rw [roundGraphSpatialAmbient_eq_tube G φ u T S hTube, S.stripMap_eq_tube hb hw,
      S.fullBoundedValue_apply]
    exact congrArg (fun a ↦ sphereProductInclusion D (S.tube (w, S.value b a)))
      (Subtype.ext (closedStripValuePoint_coe hw))
  apply MemLp.ae_eq ?_ hcomp
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have hloc : (Φ ∘ q) =ᶠ[𝓝 w] (sphereProductInclusion D ∘ stripMap (S.map b)) := by
    filter_upwards [stripClosed_mem_nhds hw] with z hz
    exact heq hz
  exact DFunLike.congr_fun hloc.fderiv_eq (1, 0)

end JainFirst.Floer.V4
