module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockC2Geometry

/-!
# The full-state weighted section for a genuinely domain-dependent continuation equation

The finite coefficient family is read on a literal spatial tube, and the
smooth-core section is exactly the weighted original residual. This is a
realization theorem for supplied exact finite features; it does not assert
that arbitrary continuation moduli spaces have an atlas or Fredholm chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripOpen_ae closedStrip_subset_closure)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes) (D : ContinuationData form)
  {L₀ L₁ : Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) (hmap : T.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hGs : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) T.radius))
  (hFs : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) T.radius))
  (hbackground : background ∈ boundedCompositionDomain U)
  (hG : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
    G (background z, x) = T.continuationPrincipalInFrame D z x)
  (hF : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
    F (background z, x) = T.continuationZerothResidualInFrame D z x)

include u hmap hbackground hG hF in
/-- A finite-feature realization on the literal native weighted state
space. The operator is given by the actual principal symbol and vertical
derivative of the real displaced continuation residual. -/
theorem spatialSection_realized_of_continuationCoefficients :
    let Ψ := T.spatialSection background U hU G F hGs hFs
    let L := T.spatialLinearization background U hU G F hGs hFs
    ContDiffOn ℝ ∞ Ψ T.region ∧ HasFDerivAt Ψ L 0 ∧
    (∀ b ∈ T.core,
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (T.map b)) Floer.closedStrip ∧
        Ψ b =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (continuationNativeResidual D (T.map b) w)) ∧
    (∀ b : W, L b =ᵐ[ν] fun w ↦
      (b.val w).2.1 + G (background w, 0) (b.val w).2.2 +
        fderiv ℝ (fun x : E ↦ F (background w, x)) 0 (b.val w).1) := by
  dsimp only
  have h0 : EqOn (fun z ↦ F (background z, 0)) (fun _ ↦ 0) Floer.openStrip := by
    intro z hz
    change F (background z, 0) = 0
    rw [hF z hz 0 (mem_ball_self T.radius_pos)]
    exact T.continuationZerothResidualInFrame_eq_zero_of_strip D u hmap hz
  have hc : ContinuousOn (fun z ↦ F (background z, 0)) Floer.closedStrip :=
    hFs.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun z _ ↦ ⟨hbackground (subset_closure (mem_range_self z)), mem_ball_self T.radius_pos⟩)
  have hzero : ∀ z ∈ Floer.closedStrip, F (background z, 0) = 0 :=
    h0.of_subset_closure hc continuousOn_const (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure
  refine ⟨T.spatialSection_smooth background U hU G F hGs hFs hbackground,
    T.spatialSection_hasFDerivAt_zero background U hU G F hGs hFs hbackground, ?_,
    T.spatialLinearization_ae background U hU G F hGs hFs hbackground⟩
  intro b hb
  refine ⟨T.map_smooth_on_core hb, ?_⟩
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  have hs := T.spatialSection_smoothCore background U hU G F hGs hFs hbackground hzero
    ξ b (T.core_subset_region hb) hξ hjet
  filter_upwards [hs, stripOpen_ae] with w hw hmem
  have hGeometry := T.frame_continuationResidual_eq_coefficients D hb ξ hξ hjet hmem
  let z : ClosedStripDomain := ⟨w, Ioo_subset_Icc_self hmem⟩
  have hx : ξ w ∈ ball 0 T.radius :=
    T.value_smooth ξ b hξ hjet z ▸ T.value_ball (T.core_subset_region hb) z
  rw [← hG w hmem _ hx, ← hF w hmem _ hx] at hGeometry
  exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·) hGeometry.symm)

end JainFirst.NativeInterface.V2.SpatialStripTube
