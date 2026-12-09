module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
public import JainFirst.Unconditional.ContinuationPreglueResidual.Frame
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored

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
  have hx : (0 : X) ∈ ball 0 W.tube.radius := mem_ball_self W.tube.radius_pos
  have hzero : (W.tube.value 0) ⟨z, hz⟩ = (0 : X) := by
    simp only [map_zero, _root_.zero_apply]
  have hTube (x : X) (hx' : x ∈ ball 0 W.tube.radius) (h0 : x = 0) :
      (W.tube.tube_frame z x hx' : X ≃L[ℝ] X) = W.tube.tube_frame z 0 hx := by
    subst x
    rfl
  have hFrame : (W.tube.frame 0 z : X ≃L[ℝ] X) = W.tube.tube_frame z 0 hx :=
    (W.tube.frame_eq_tubeFrame W.tube.zero_mem_region hz).trans (hTube _ _ hzero)
  have hCentre : W.tube.tube (z, 0) = stripMap centre z := by
    have h := W.tube.stripMap_eq_tube W.tube.zero_mem_region hz
    simpa [W.centre_map] using h.symm
  have hRead : ∀ q ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) W.tube.radius,
      A.readout (stripMap W.features q, x) = incl (W.tube.tube (q, x)) := by
    intro q hq x hx
    exact W.readout_tube q hq x (by simpa only [W.tube_radius] using hx)
  have h := readout_vertical_tube_frame W.tube incl (stripMap W.features)
    A.readout A.readout_smooth hRead hz hx v
  calc
    _ = ((fderiv ℝ A.readout (stripMap W.features z, 0)).comp
        (ContinuousLinearMap.inr ℝ F X)) (W.tube.tube_frame z 0 hx v) :=
      congrArg (fun e : X ≃L[ℝ] X ↦
        ((fderiv ℝ A.readout (stripMap W.features z, 0)).comp
          (ContinuousLinearMap.inr ℝ F X)) (e v)) hFrame
    _ = (show Amb from mfderiv I 𝓘(ℝ, Amb) incl (W.tube.tube (z, 0)) v) := h
    _ = _ := congrArg (fun p : M ↦ (show Amb from mfderiv I 𝓘(ℝ, Amb) incl p v)) hCentre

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
        ‖W.tube.frame 0 z v‖ ≤
          B * ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) v)‖ := by
  obtain ⟨B, hB, hBound⟩ := exists_uniform_tube_centre_frame_bound incl A.readout
    A.readout_smooth A.featureSet_compact A.readout_injective
  refine ⟨B, hB, fun centre W z hz v ↦ ?_⟩
  have hx : (0 : X) ∈ ball 0 W.tube.radius := mem_ball_self W.tube.radius_pos
  have hzero : (W.tube.value 0) ⟨z, hz⟩ = (0 : X) := by
    simp only [map_zero, _root_.zero_apply]
  have hTube (x : X) (hx' : x ∈ ball 0 W.tube.radius) (h0 : x = 0) :
      (W.tube.tube_frame z x hx' : X ≃L[ℝ] X) = W.tube.tube_frame z 0 hx := by
    subst x
    rfl
  have hFrame : (W.tube.frame 0 z : X ≃L[ℝ] X) = W.tube.tube_frame z 0 hx :=
    (W.tube.frame_eq_tubeFrame W.tube.zero_mem_region hz).trans (hTube _ _ hzero)
  have hCentre : W.tube.tube (z, 0) = stripMap centre z := by
    simpa [W.centre_map] using (W.tube.stripMap_eq_tube W.tube.zero_mem_region hz).symm
  have hRead : ∀ q ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) W.tube.radius,
      A.readout (stripMap W.features q, x) = incl (W.tube.tube (q, x)) := by
    intro q hq x hx
    exact W.readout_tube q hq x (by simpa only [W.tube_radius] using hx)
  have h := hBound δ W.planes W.tube (stripMap W.features)
    (fun q _ ↦ W.features_mem (stripParameter q.1, chordParameter q.2)) hRead z hz v
  calc
    ‖W.tube.frame 0 z v‖ = ‖W.tube.tube_frame z 0 hx v‖ :=
      congrArg (fun e : X ≃L[ℝ] X ↦ ‖e v‖) hFrame
    _ ≤ B * ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (W.tube.tube (z, 0)) v)‖ := h
    _ = _ := congrArg (fun a : Amb ↦ B * ‖a‖)
      (congrArg (fun p : M ↦ (show Amb from mfderiv I 𝓘(ℝ, Amb) incl p v)) hCentre)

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
      ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap (preglue R) z)
        (continuationNativeResidual K (preglue R) z))‖ ≤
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
      _ ≤ M * ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap (preglue R) z)
          (continuationNativeResidual K (preglue R) z))‖ :=
        hFrame (preglue R) (T.frames R hR) z hzS _
      _ ≤ M * (B * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left (hPhysicalR z hz) hM.le
      _ = _ := by ring
  · exact hsupport R hR

end UniformFrame

end JainFirst.Unconditional.ContinuationPreglueResidual
