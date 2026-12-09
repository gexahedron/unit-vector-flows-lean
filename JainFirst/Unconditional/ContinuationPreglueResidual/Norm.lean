module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Transfer of the physical defect into the same retained equation norm

Every admissible retained frame family carries one smooth readout over one
compact set of features. Its vertical derivative at the centre is injective.
Compactness therefore gives a single lower norm bound before the neck is
chosen. Differentiating the actual `readout_tube` identity identifies that
derivative with the ambient inclusion composed with the inverse of the
retained tube frame. Hence an ambient physical residual estimate controls the
literal framed residual, uniformly in the neck and without selecting another
frame family.

Only the centre and its true fibre derivative are used. No equality between
different nonlinear tubes, and no continuity or reselection of the retained
frames, is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

section OneSection

variable {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- The vertical derivative of the fixed readout takes the actual retained
centre-frame coordinate to the ambient inclusion of the original tangent. -/
theorem readout_vertical_centre_frame {z : Point} (hz : z ∈ Floer.closedStrip) (v : X) :
    ((fderiv ℝ A.readout (stripMap W.features z, 0)).comp
      (ContinuousLinearMap.inr ℝ F X)) (W.tube.frame 0 z v) =
        mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) v := by
  let fibre : X → M := fun y ↦ W.tube.tube (z, y)
  have hx : (0 : X) ∈ ball 0 W.tube.radius := mem_ball_self W.tube.radius_pos
  have hs : ContMDiffOn 𝓘(ℝ, X) I ∞ fibre (ball 0 W.tube.radius) :=
    W.tube.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hy ↦ ⟨hz, hy⟩)
  have hd := ((hs 0 hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hi := incl.contMDiff.mdifferentiableAt (by simp) (x := fibre 0)
  have he : (fun y ↦ A.readout (stripMap W.features z, y)) =ᶠ[𝓝 (0 : X)] incl ∘ fibre := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact W.readout_tube z hz y (by simpa only [W.tube_radius] using hy)
  have hF := ((A.readout_smooth.differentiable (by simp) (stripMap W.features z, 0)).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right (stripMap W.features z) 0)).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp 0 hi hd
  rw [mfderiv_eq_fderiv] at hD
  have hFrame : (W.tube.frame 0 z : X ≃L[ℝ] X) = W.tube.tube_frame z 0 hx := by
    simpa using W.tube.frame_eq_tubeFrame W.tube.zero_mem_region hz
  have hCentre : fibre 0 = stripMap centre z := by
    have h := W.tube.stripMap_eq_tube W.tube.zero_mem_region hz
    simpa [fibre, W.centre_map] using h.symm
  have hVertical : (fderiv ℝ A.readout (stripMap W.features z, 0)).comp
      (ContinuousLinearMap.inr ℝ F X) =
        (mfderiv I 𝓘(ℝ, Amb) incl (fibre 0)).comp (mfderiv 𝓘(ℝ, X) I fibre 0) :=
    hF.fderiv.symm.trans hD
  rw [hVertical, ContinuousLinearMap.comp_apply, hFrame]
  have hInverse := W.tube.tube_frame_symm z 0 hx (W.tube.tube_frame z 0 hx v)
  change (W.tube.tube_frame z 0 hx).symm (W.tube.tube_frame z 0 hx v) =
    mfderiv 𝓘(ℝ, X) I fibre 0 (W.tube.tube_frame z 0 hx v) at hInverse
  rw [ContinuousLinearEquiv.symm_apply_apply] at hInverse
  rw [← hInverse, hCentre]

/-- A bound for the actual unweighted framed centre residual gives the
original weighted `L⁴` norm of the same restored section. -/
theorem section_zero_norm_le {rate R c B : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hc : |c| ≤ R / 2)
    (hbound : ∀ z ∈ residualWindow c,
      ‖W.tube.frame 0 z (continuationNativeResidual K centre z)‖ ≤
        B * Real.exp (-(rate * (R / 2))))
    (hsupport : ∀ z ∈ Floer.openStrip, 1 < |z.1 - c| →
      continuationNativeResidual K centre z = 0) :
    ‖W.sectionMap 0‖ ≤ (B * Real.exp δ * (2 : ℝ) ^ (1 / (4 : ℝ))) *
      Real.exp (-(((rate - δ) / 2) * R)) := by
  exact norm_weighted_residual_le (W.sectionMap 0) W.sectionMap_zero_ae hδ hB hc hbound
    (fun z hz ho ↦ by rw [hsupport z hz ho, map_zero])

end OneSection

section UniformFrame

variable [FiniteDimensional ℝ X]

/-- One bound for the retained centre frames of every section with the
same fixed coefficient/readout data. The constant is chosen before the
centre map, tube, section, source point or tangent vector. -/
theorem exists_uniform_centre_frame_bound (A : FixedCoefficients incl F) :
    ∃ B > (0 : ℝ), ∀ (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre),
      ∀ z ∈ Floer.closedStrip, ∀ v : X,
        ‖W.tube.frame 0 z v‖ ≤ B * ‖mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) v‖ := by
  let D (f : F) : X →L[ℝ] Amb :=
    (fderiv ℝ A.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ F X)
  have hD : Continuous D :=
    ((A.readout_smooth.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  obtain ⟨B, hB, hBound⟩ := exists_norm_bounds_of_compact_injective_family
    A.featureSet_compact D hD.continuousOn A.readout_injective
  refine ⟨B, hB, fun centre W z hz v ↦ ?_⟩
  have h := (hBound (stripMap W.features z) (W.features_mem _) (W.tube.frame 0 z v)).2
  change ‖W.tube.frame 0 z v‖ ≤ B *
    ‖((fderiv ℝ A.readout (stripMap W.features z, 0)).comp
      (ContinuousLinearMap.inr ℝ F X)) (W.tube.frame 0 z v)‖ at h
  rwa [readout_vertical_centre_frame W hz v] at h

/-- Transfer an eventual ambient physical residual estimate to the exact
retained section family. Every tube, full endpoint path, boundary track and
the original weight stays fixed. The quantitative constant is independent of
the neck and of the proof that the neck lies above the retained threshold. -/
theorem exists_restoredResidual_bound_of_ambient
    {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) (rate : ℝ) (c : ℝ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → |c R| ≤ R / 2)
    (hphysical : ∃ B > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ z ∈ residualWindow (c R),
      ‖mfderiv I 𝓘(ℝ, Amb) incl (stripMap (preglue R) z)
        (continuationNativeResidual K (preglue R) z)‖ ≤
          B * Real.exp (-(rate * (R / 2))))
    (hsupport : ∀ (R : ℝ), T.start ≤ R → ∀ z ∈ Floer.openStrip,
      1 < |z.1 - c R| → continuationNativeResidual K (preglue R) z = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ‖(T.frames R hR).sectionMap 0‖ ≤ C * Real.exp (-(((rate - δ) / 2) * R)) := by
  obtain ⟨M, hM, hFrame⟩ := exists_uniform_centre_frame_bound (K := K) (δ := δ)
    (lower := lower) (upper := upper) (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := input) (output := output) T.coefficients
  obtain ⟨B, hB, hPhysical⟩ := hphysical
  refine ⟨M * B * Real.exp δ * (2 : ℝ) ^ (1 / (4 : ℝ)), by positivity, ?_⟩
  filter_upwards [hPhysical, eventually_ge_atTop (0 : ℝ)] with R hPhysicalR hR₀
  intro hR
  apply section_zero_norm_le (T.frames R hR) hδ (mul_nonneg hM.le hB.le) (hc R hR₀)
  · intro z hz
    have hzS : z ∈ Floer.closedStrip := Ioo_subset_Icc_self (mem_residualWindow_iff.1 hz).2
    calc
      _ ≤ M * ‖mfderiv I 𝓘(ℝ, Amb) incl (stripMap (preglue R) z)
          (continuationNativeResidual K (preglue R) z)‖ :=
        hFrame (preglue R) (T.frames R hR) z hzS _
      _ ≤ M * (B * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left (hPhysicalR z hz) hM.le
      _ = _ := by ring
  · exact hsupport R hR

end UniformFrame

end JainFirst.Unconditional.ContinuationPreglueResidual
