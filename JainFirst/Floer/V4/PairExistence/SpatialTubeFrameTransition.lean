module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import JainFirst.Native.StripAnalysis.SpatialStripCRFrameTransition
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Exact geometric transition for the actual spatial strip tube

The fibre Jacobian of the real coordinate tube is the composition of the
prescribed geometric frames. On the open strip the genuine geometric
residual in the spatial frame is the chart residual pulled back by this
Jacobian, including its zeroth-order derivative along an actual zero.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripChartZerothOrder stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)

variable (T : SpatialStripTube I (M := M) δ P)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)

/-- The geometric tube read in the prescribed manifold chart. -/
@[expose] def coordinateTube : Point × E → E := ψ ∘ T.tube

omit [IsManifold I ∞ M] in
private theorem tube_contMDiffAt_of_interior {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) : ContMDiffAt 𝓘(ℝ, Point × E) I ∞ T.tube (z, x) :=
  (T.tube_smooth (z, x) ⟨Ioo_subset_Icc_self hz, hx⟩).contMDiffAt
    (prod_mem_nhds (stripClosed_mem_nhds hz) (isOpen_ball.mem_nhds hx))

omit [IsManifold I ∞ M] in
/-- The actual coordinate tube has the ordinary smoothness needed to
differentiate its two slices at an open-strip point. -/
theorem contDiffAt_coordinateTube {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : T.tube (z, x) ∈ ψ.source) :
    ContDiffAt ℝ ∞ (T.coordinateTube ψ) (z, x) :=
  (((ψ.contMDiffOn (T.tube (z, x)) hy).contMDiffAt (ψ.open_source.mem_nhds hy)).comp
    (z, x) (T.tube_contMDiffAt_of_interior hz hx)).contDiffAt

/-- The genuine derivative from spatial fibre coordinates to the manifold
chart is the composition of exactly the two geometric frames. -/
def coordinateTubeFibreEquiv (z : Point) (x : E) (hx : x ∈ ball 0 T.radius)
    (hy : T.tube (z, x) ∈ ψ.source) : E ≃L[ℝ] E :=
  (T.tube_frame z x hx).symm.trans (partialChartFrame ψ (T.tube (z, x)) hy)

omit [IsManifold I ∞ M] in
theorem chartFibreFDeriv_coordinateTube_eq {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : T.tube (z, x) ∈ ψ.source) :
    chartFibreFDeriv (T.coordinateTube ψ) z x = (T.coordinateTubeFibreEquiv ψ z x hx hy).toContinuousLinearMap := by
  let f := fun q : E ↦ T.tube (z, q)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    ((T.tube_contMDiffAt_of_interior hz hx).comp x
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hd : (T.tube_frame z x hx).symm.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I f x :=
    ContinuousLinearMap.ext (T.tube_frame_symm z x hx)
  have hread : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ f) x = fderiv ℝ (ψ ∘ f) x := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have h := hread.symm.trans (mfderiv_comp x hψ hf)
  erw [← partialChartFrame_toContinuousLinearMap ψ (T.tube (z, x)) hy, ← hd] at h
  exact h

omit [IsManifold I ∞ M] in
private theorem chartBaseFDeriv_coordinateTube_apply {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : T.tube (z, x) ∈ ψ.source) (a : Point) :
    chartBaseFDeriv (T.coordinateTube ψ) z x a =
      partialChartFrame ψ (T.tube (z, x)) hy
        (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z a) := by
  let f := fun w : Point ↦ T.tube (w, x)
  have hf : MDifferentiableAt 𝓘(ℝ, Point) I f z :=
    ((T.tube_contMDiffAt_of_interior hz hx).comp z
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hread : mfderiv 𝓘(ℝ, Point) 𝓘(ℝ, E) (ψ ∘ f) z = fderiv ℝ (ψ ∘ f) z := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hv := DFunLike.congr_fun (hread.symm.trans (mfderiv_comp z hψ hf)) a
  erw [← partialChartFrame_toContinuousLinearMap ψ (T.tube (z, x)) hy] at hv
  exact hv

variable (J : SmoothAlmostComplexStructure I M)

/-- The geometric strip residual with displacement held fixed, read in the
actual spatial derivative frame of the tube. -/
@[expose] def geometricResidualInFrame (z : Point) (x : E) : E := by
  classical
  exact if hx : x ∈ ball 0 T.radius then
    T.tube_frame z x hx
      (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0) +
        J.toEndomorphism (T.tube (z, x)) (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1)))
    else 0

/-- The actual geometric residual is exactly the chart residual pulled back
by the actual inverse fibre Jacobian. -/
theorem geometricResidualInFrame_eq_coordinateTube {z : Point} (hz : z ∈ Floer.openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : T.tube (z, x) ∈ ψ.source) :
    T.geometricResidualInFrame J z x = (chartFibreFDeriv (T.coordinateTube ψ) z x).inverse
      (spatialChartCRResidual (T.coordinateTube ψ) (J.chartPushforward ψ.toOpenPartialHomeomorph)
        (1, 0) (0, 1) z x) := by
  let f := fun w : Point ↦ T.tube (w, x)
  let Jψ := J.chartPushforward ψ.toOpenPartialHomeomorph
  let C := partialChartFrame ψ (T.tube (z, x)) hy
  let G := T.coordinateTubeFibreEquiv ψ z x hx hy
  let dₛ := mfderiv 𝓘(ℝ, Point) I f z (1, 0)
  let dₜ := mfderiv 𝓘(ℝ, Point) I f z (0, 1)
  have hb (a : Point) : chartBaseFDeriv (T.coordinateTube ψ) z x a =
      C (mfderiv 𝓘(ℝ, Point) I f z a) := T.chartBaseFDeriv_coordinateTube_apply ψ hz hx hy a
  have hR : spatialChartCRResidual (T.coordinateTube ψ) Jψ (1, 0) (0, 1) z x =
      C (dₛ + J.toEndomorphism (T.tube (z, x)) dₜ) := by
    unfold spatialChartCRResidual
    rw [hb, hb, map_add]
    exact congrArg (C dₛ + ·) (partialChartFrame_structure J ψ hy dₜ).symm
  rw [T.chartFibreFDeriv_coordinateTube_eq ψ hz hx hy, ContinuousLinearMap.inverse_equiv]
  change T.geometricResidualInFrame J z x = G.symm
    (spatialChartCRResidual (T.coordinateTube ψ) Jψ (1, 0) (0, 1) z x)
  rw [hR]
  simp only [geometricResidualInFrame, dite_eq_left hx]
  change T.tube_frame z x hx (dₛ + J.toEndomorphism (T.tube (z, x)) dₜ) =
    T.tube_frame z x hx (C.symm (C (dₛ + J.toEndomorphism (T.tube (z, x)) dₜ)))
  rw [C.symm_apply_apply]

variable [I.Boundaryless] [CompleteSpace E]

/-- The first fibre derivative of the actual spatial zeroth-order residual
is exactly the completed operator's native coordinate-change coefficient. -/
theorem fderiv_geometricResidualInFrame_eq_pullback {z : Point} (hz : z ∈ Floer.openStrip)
    (hy : T.tube (z, 0) ∈ ψ.source) (hzero : T.geometricResidualInFrame J z 0 = 0) :
    let Φ := T.coordinateTube ψ
    let A := J.chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : Point ↦ Φ (w, 0)
    let S := stripChartZerothOrder A w
    fderiv ℝ (T.geometricResidualInFrame J z) 0 = stripPullbackZerothOrder G H (A ∘ w) S z := by
  let Φ := T.coordinateTube ψ
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  let G := T.coordinateTubeFibreEquiv ψ z 0 (mem_ball_self T.radius_pos) hy
  have hball : (0 : E) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
  have hΦ := (T.contDiffAt_coordinateTube ψ hz hball hy).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have htarget : Φ (z, 0) ∈ ψ.target := ψ.map_source hy
  have hA : DifferentiableAt ℝ A (Φ (z, 0)) :=
    (((contDiffOn_partialChartStructure J ψ) _ htarget).contDiffAt
      (ψ.open_target.mem_nhds htarget)).differentiableAt (by simp)
  have hG : chartFibreFDeriv Φ z 0 = G.toContinuousLinearMap :=
    T.chartFibreFDeriv_coordinateTube_eq ψ hz hball hy
  have hInv : (chartFibreFDeriv Φ z 0).IsInvertible := ⟨G, hG.symm⟩
  have hZ : spatialChartCRResidual Φ A (1, 0) (0, 1) z 0 = 0 := by
    have h := T.geometricResidualInFrame_eq_coordinateTube ψ J hz hball hy
    change T.geometricResidualInFrame J z 0 = (chartFibreFDeriv Φ z 0).inverse
      (spatialChartCRResidual Φ A (1, 0) (0, 1) z 0) at h
    rw [hzero, hG, ContinuousLinearMap.inverse_equiv] at h
    exact G.symm.injective (h.symm.trans G.symm.map_zero.symm)
  have hψNear : ∀ᶠ x : E in 𝓝 0, T.tube (z, x) ∈ ψ.source :=
    ((T.tube_contMDiffAt_of_interior hz hball).continuousAt.comp
      (hasFDerivAt_insertFibre z (0 : E)).continuousAt).eventually (ψ.open_source.mem_nhds hy)
  have he : T.geometricResidualInFrame J z =ᶠ[𝓝 (0 : E)] fun x ↦
      (chartFibreFDeriv Φ z x).inverse (spatialChartCRResidual Φ A (1, 0) (0, 1) z x) := by
    filter_upwards [isOpen_ball.mem_nhds hball, hψNear] with x hx hψ
    exact T.geometricResidualInFrame_eq_coordinateTube ψ J hz hx hψ
  dsimp only
  rw [he.fderiv_eq]
  exact fderiv_spatialStripCRResidual_eq_pullbackZerothOrder hz hΦ hA hInv hZ

end JainFirst.NativeInterface.V2.SpatialStripTube
