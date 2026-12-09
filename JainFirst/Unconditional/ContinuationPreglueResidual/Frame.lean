module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Uniform comparison with the actual retained fibre derivative

A fixed smooth ambient readout over a compact feature set, with injective
vertical derivative at every centre, controls the inverse native tube frame
uniformly. The frame identity follows by differentiating the actual fibre
readout; no independently prescribed frame or coordinate equality is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X}

omit [IsManifold I ∞ M] in
/-- Differentiating the same ambient fibre readout identifies its vertical
derivative with the inclusion of the inverse native tube frame. The statement
holds at every actual fibre point, including its centre. -/
theorem readout_vertical_tube_frame
    (S : SpatialStripTube I (M := M) δ planes)
    (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (features : Point → F)
    (readout : F × X → Amb) (hReadout : ContDiff ℝ ∞ readout)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) S.radius,
      readout (features z, x) = incl (S.tube (z, x)))
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : X} (hx : x ∈ ball 0 S.radius)
    (v : X) :
    ((fderiv ℝ readout (features z, x)).comp
      (ContinuousLinearMap.inr ℝ F X)) (S.tube_frame z x hx v) =
        mfderiv I 𝓘(ℝ, Amb) incl (S.tube (z, x)) v := by
  let fibre : X → M := fun y ↦ S.tube (z, y)
  have hs : ContMDiffOn 𝓘(ℝ, X) I ∞ fibre (ball 0 S.radius) :=
    S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hy ↦ ⟨hz, hy⟩)
  have hd := ((hs x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hi := incl.contMDiff.mdifferentiableAt (by simp) (x := fibre x)
  have he : (fun y ↦ readout (features z, y)) =ᶠ[𝓝 x] incl ∘ fibre := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hRead z hz y hy
  have hF := ((hReadout.differentiable (by simp) (features z, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (features z) x)).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp x hi hd
  rw [mfderiv_eq_fderiv] at hD
  have hVertical : (fderiv ℝ readout (features z, x)).comp
      (ContinuousLinearMap.inr ℝ F X) =
        (mfderiv I 𝓘(ℝ, Amb) incl (fibre x)).comp (mfderiv 𝓘(ℝ, X) I fibre x) :=
    hF.fderiv.symm.trans hD
  calc
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (fibre x))
        (mfderiv 𝓘(ℝ, X) I fibre x (S.tube_frame z x hx v)) :=
      DFunLike.congr_fun hVertical _
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (fibre x))
        ((S.tube_frame z x hx).symm (S.tube_frame z x hx v)) :=
      congrArg (mfderiv I 𝓘(ℝ, Amb) incl (fibre x))
        (S.tube_frame_symm z x hx (S.tube_frame z x hx v)).symm
    _ = _ := congrArg (mfderiv I 𝓘(ℝ, Amb) incl (fibre x))
      ((S.tube_frame z x hx).symm_apply_apply v)

variable [FiniteDimensional ℝ X]

omit [IsManifold I ∞ M] in
/-- Compactness of the fixed feature carrier gives a bound for every centre
frame of every tube read by the same data. The constant precedes the choice
of tube and its features, so it remains uniform in a continuation neck. -/
theorem exists_uniform_tube_centre_frame_bound
    (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb)
    (readout : F × X → Amb) (hReadout : ContDiff ℝ ∞ readout)
    {featuresSet : Set F} (hCompact : IsCompact featuresSet)
    (hInjective : ∀ f ∈ featuresSet,
      Injective ((fderiv ℝ readout (f, 0)).comp (ContinuousLinearMap.inr ℝ F X))) :
    ∃ B > (0 : ℝ), ∀ (δ' : ℝ) (planes' : Bool → ℝ → Submodule ℝ X)
      (S : SpatialStripTube I (M := M) δ' planes')
      (features : Point → F),
      (∀ z ∈ Floer.closedStrip, features z ∈ featuresSet) →
      (∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) S.radius,
        readout (features z, x) = incl (S.tube (z, x))) →
      ∀ z ∈ Floer.closedStrip, ∀ v : X,
        ‖S.tube_frame z 0 (mem_ball_self S.radius_pos) v‖ ≤
          B * ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (S.tube (z, 0)) v)‖ := by
  let D (f : F) : X →L[ℝ] Amb :=
    (fderiv ℝ readout (f, 0)).comp (ContinuousLinearMap.inr ℝ F X)
  have hD : Continuous D :=
    ((hReadout.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  obtain ⟨B, hB, hBound⟩ := exists_norm_bounds_of_compact_injective_family
    hCompact D hD.continuousOn hInjective
  refine ⟨B, hB, fun δ' planes' S features hFeatures hRead z hz v ↦ ?_⟩
  have h := (hBound (features z) (hFeatures z hz)
    (S.tube_frame z 0 (mem_ball_self S.radius_pos) v)).2
  change ‖S.tube_frame z 0 (mem_ball_self S.radius_pos) v‖ ≤ B *
    ‖((fderiv ℝ readout (features z, 0)).comp (ContinuousLinearMap.inr ℝ F X))
      (S.tube_frame z 0 (mem_ball_self S.radius_pos) v)‖ at h
  rwa [readout_vertical_tube_frame S incl features readout hReadout hRead hz
    (mem_ball_self S.radius_pos) v] at h

end JainFirst.Unconditional.ContinuationPreglueResidual
