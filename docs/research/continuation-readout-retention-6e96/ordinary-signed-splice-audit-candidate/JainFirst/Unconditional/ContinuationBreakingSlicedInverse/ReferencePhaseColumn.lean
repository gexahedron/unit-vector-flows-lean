module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase

/-!
# The original phase column through the actual physical translation

The phase test belongs to its original earlier-neck reference tube. The
ordinary component may use a different, spatially varying frame. Only the
image of the physical translation vector is relevant to the phase response.

The exact scalar formula below follows from the production completed-column
value theorem. The geometric bridge differentiates an equality of the actual
reference and current tubes on the original fibre ball. It therefore reads
the original physical tangent vector in the original reference frame.
Neither an ordinary-to-current constant matrix nor a new reference phase is
assumed. The final estimates retain the directional and smooth weight-gauge
factors, and conclude the original delta-over-neck error, not exact response
one at finite neck.

This source candidate is UNCOMPILED. Its actual ordinary-cutoff application
still has to attach the already constructed same-Q patch identity and the
original completed translation/kernel representative. Those facts are
separate from the phase estimate and are not inferred from normalization.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.ContinuationPhysicalPhase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CompletedColumn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- The exact completed-column calculation needs the image of the supplied
physical vector only. The patch and comparison may differ on other vectors;
the reference field may vary over the original compact test support. -/
theorem scaled_phase_physicalPatchedColumn_of_vector_readback
    (v : StripW1p δ P 4) (ξ ζ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest E) (a α : ℝ) (hα : |α| ≤ δ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hRead : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      e (b.toFun z (ξ (z + (a, 0)))) = ζ (z + (a, 0))) :
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e
        (physicalPatchedColumn v a α hα b) =
      ∫ w, (K.cutoff w * K.covector (ζ w)) *
        Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := physicalPatchedColumn v a α hα b
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector (ζ w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [physicalPatchedColumn_value_ae v ξ hValue a α hα b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let Z := ζ (z + (a, 0))
    have hField : e ((u.val z).1) = γ • (η • Z) := by
      rw [hz]
      change e (γ • b.toFun z (η • ξ (z + (a, 0)))) = γ • (η • Z)
      simp only [map_smul, hRead z hs, Z]
    rw [hField]
    simp only [map_smul, smul_eq_mul]
    dsimp only [g, γ, η, Z, Prod.fst_add]
    rw [add_sub_cancel_right]
    have hExp :
        Real.exp (δ * |a| - δ * Real.sqrt (z.1 ^ 2 + 1) + α * (z.1 + a)) =
          Real.exp (δ * |a|) * Real.exp (-δ * |z.1|) *
            Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) *
            Real.exp (α * (z.1 + a)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
  · have hZero : K.cutoff (z + (a, 0)) = 0 := image_eq_zero_of_notMem_tsupport hs
    simp [g, hZero]

/-- Only the compactly supported density must be continuous. The reference
frame need not describe the ordinary component outside its original window. -/
private theorem referenceMoment_error_le
    (K : InteriorPhaseTest E) (ζ : Point → E)
    (hDensity : Continuous (phaseColumnDensity K ζ))
    (hOne : (∫ w, K.cutoff w * K.covector (ζ w)) = 1)
    {g : Point → ℝ} (hg : Continuous g) {ε : ℝ}
    (hε : ∀ w ∈ tsupport K.cutoff, |g w - 1| ≤ ε) :
    |(∫ w, phaseColumnDensity K ζ w * g w ∂ν) - 1| ≤
      ε * ∫ w, |phaseColumnDensity K ζ w| ∂ν := by
  let d := phaseColumnDensity K ζ
  have hc := hasCompactSupport_phaseColumnDensity K ζ
  have hdi : Integrable d ν := hDensity.integrable_of_hasCompactSupport hc
  have hgi : Integrable (fun w ↦ d w * g w) ν :=
    (hDensity.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdiff : Integrable (fun w ↦ d w * (g w - 1)) ν :=
    (hDensity.mul (hg.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hEq : (fun w ↦ d w * g w - d w) = (fun w ↦ d w * (g w - 1)) := by
    funext w
    ring
  change |(∫ w, d w * g w ∂ν) - 1| ≤ ε * ∫ w, |d w| ∂ν
  rw [← integral_phaseColumnDensity K ζ hOne, ← integral_sub hgi hdi, hEq,
    ← integral_const_mul]
  calc
    |∫ w, d w * (g w - 1) ∂ν| ≤ ∫ w, |d w * (g w - 1)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (fun w ↦ d w * (g w - 1)))
    _ ≤ ∫ w, ε * |d w| ∂ν := by
      apply integral_mono_ae hdiff.abs (hdi.abs.const_mul ε)
      filter_upwards with w
      by_cases hw : w ∈ tsupport K.cutoff
      · rw [abs_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hε w hw) (abs_nonneg _)
      · have hz : d w = 0 := by
          simp [d, phaseColumnDensity, image_eq_zero_of_notMem_tsupport hw]
        simp [hz]

end CompletedColumn

section OriginalReference

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {δ : ℝ} {P Q P₀ : Bool → ℝ → Submodule ℝ E}

/-- Differentiate the literal comparison of two actual physical tubes at
their common centre. This identifies the same tangent vector in their
prescribed frames; equality of arbitrary ambient extensions is not used. -/
theorem reference_frame_of_actual_tube_comparison
    (S : SpatialStripTube I (M := M) δ P₀)
    (W : SpatialStripTube I (M := M) δ Q)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (e : E ≃L[ℝ] E) (q₀ q : Point)
    (hq₀ : q₀ ∈ Floer.openStrip) (hq : q ∈ Floer.openStrip)
    (hCompare : ∀ v ∈ ball (0 : E) W.radius,
      S.tube (q₀, e v) = W.tube (q, v))
    (v : E) :
    e (W.frame 0 q v) = S.frame 0 q₀ v := by
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hClosed : Floer.openStrip ⊆ Floer.closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self hz
  have hAmbient : ContDiffOn ℝ ∞ (fun p : Point × E ↦ i (S.tube p))
      (Floer.openStrip ×ˢ ball (0 : E) S.radius) :=
    (i.contMDiff.comp_contMDiffOn
      (S.tube_smooth.mono (prod_mono hClosed Subset.rfl))).contDiffOn
  have hFibre : ContDiffAt ℝ ∞ (fun a : E ↦ i (S.tube (q₀, a))) 0 :=
    (hAmbient.contDiffAt ((hOpen.prod isOpen_ball).mem_nhds
      ⟨hq₀, mem_ball_self S.radius_pos⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
  have hD : HasFDerivAt (fun a : E ↦ i (S.tube (q₀, a)))
      (referenceTubeAmbientVertical S i q₀) (e 0) := by
    simpa only [map_zero, referenceTubeAmbientVertical] using
      (hFibre.differentiableAt (by simp)).hasFDerivAt
  have hComp := hD.comp 0 e.toContinuousLinearMap.hasFDerivAt
  have hEq :
      (fun a : E ↦ i (S.tube (q₀, e a))) =ᶠ[𝓝 (0 : E)]
        (fun a : E ↦ i (W.tube (q, a))) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self W.radius_pos))
      (fun a ha ↦ congrArg i (hCompare a ha))
  have hDer :
      (referenceTubeAmbientVertical S i q₀).comp e.toContinuousLinearMap =
        referenceTubeAmbientVertical W i q :=
    hComp.fderiv.symm.trans (hEq.fderiv_eq (𝕜 := ℝ))
  have hCentre : S.tube (q₀, 0) = W.tube (q, 0) := by
    simpa only [map_zero] using hCompare 0 (mem_ball_self W.radius_pos)
  have hVec := congrArg (fun L : E →L[ℝ] A ↦ L (W.frame 0 q v)) hDer
  change referenceTubeAmbientVertical S i q₀ (e (W.frame 0 q v)) =
    referenceTubeAmbientVertical W i q (W.frame 0 q v) at hVec
  rw [referenceTubeAmbientVertical_apply S i hq₀,
    referenceTubeAmbientVertical_apply W i hq,
    ContinuousLinearEquiv.symm_apply_apply, hCentre] at hVec
  have hTangent :=
    i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (W.tube (q, 0)) hVec
  apply (S.frame 0 q₀).symm.injective
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hTangent

variable {form : SmoothTwoForm I M} {Pdata : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord Pdata L₀ L₁}
  {u : Strip Pdata input output} {a₀ : ℝ}

/-- Continuity of the actual normalized density follows on the original
reference window and extends by its original compact interior cutoff. No
global ordinary-component interpretation of the reference tube is needed. -/
theorem originalReferencePhase_translation_density_continuous
    (S : SpatialStripTube I (M := M) δ P₀)
    (D : OriginalReferencePhase u S a₀)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) :
    Continuous (phaseColumnDensity D.test
      (fun w ↦ S.frame 0 (w - (a₀, 0))
        (mfderiv IP I (stripMap u.map) w (1, 0)))) := by
  have hShift : MapsTo (fun w : Point ↦ w - (a₀, 0))
      (componentPhaseWindow D.width) Floer.openStrip := by
    intro w hw
    change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using hw.2
  have hField : ContDiffOn ℝ ∞
      (fun w ↦ S.frame 0 (w - (a₀, 0))
        (mfderiv IP I (stripMap u.map) w (1, 0)))
      (componentPhaseWindow D.width) :=
    contDiffOn_reference_longitudinal S i u
      (componentPhaseWindow_subset_openStrip D.width)
      (fun w ↦ w - (a₀, 0))
      (contDiff_id.sub contDiff_const).contDiffOn hShift D.centre
  have hCovector := D.test.covector.contDiff.comp_contDiffOn hField
  change Continuous (fun w ↦ D.test.cutoff w * D.test.covector
    (S.frame 0 (w - (a₀, 0)) (mfderiv IP I (stripMap u.map) w (1, 0))))
  exact (hCovector.contDiff_smul_of_tsupport_subset
    (isOpen_componentPhaseWindow D.width) D.test.smooth.contDiffOn D.test_support).continuous

/-- A spatially varying ordinary-to-current frame reads the original
physical translation correctly in the retained reference frame. The patch
identity is the literal actual-frame composition, not a constant alignment
between the ordinary chart and the reference chart. -/
theorem originalReferencePhase_actualPatch_translation_readback
    (S : SpatialStripTube I (M := M) δ P₀)
    (D : OriginalReferencePhase u S a₀)
    (C : SpatialStripTube I (M := M) δ P)
    (W : SpatialStripTube I (M := M) δ Q)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (a : ℝ) (e : E ≃L[ℝ] E)
    (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hCompare : ∀ w ∈ tsupport D.test.cutoff, ∀ v ∈ ball (0 : E) W.radius,
      S.tube (w - (a₀, 0), e v) = W.tube (w - (a, 0), v))
    (hPatch : ∀ w ∈ tsupport D.test.cutoff,
      b.toFun (w - (a, 0)) =
        (W.frame 0 (w - (a, 0))).toContinuousLinearMap.comp
          (C.frame 0 w).symm.toContinuousLinearMap)
    (w : Point) (hw : w ∈ tsupport D.test.cutoff) :
    e (b.toFun (w - (a, 0))
      (C.frame 0 w (mfderiv IP I (stripMap u.map) w (1, 0)))) =
        S.frame 0 (w - (a₀, 0)) (mfderiv IP I (stripMap u.map) w (1, 0)) := by
  have hShift (r : ℝ) : w - (r, 0) ∈ Floer.openStrip := by
    change (w - (r, 0)).2 ∈ Ioo (0 : ℝ) 1
    have hi : w.2 ∈ Ioo (0 : ℝ) 1 := D.test.interior hw
    simpa only [Prod.snd_sub, sub_zero] using hi
  rw [hPatch w hw]
  change e (W.frame 0 (w - (a, 0))
    ((C.frame 0 w).symm
      (C.frame 0 w (mfderiv IP I (stripMap u.map) w (1, 0))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact reference_frame_of_actual_tube_comparison S W i e
    (w - (a₀, 0)) (w - (a, 0)) (hShift a₀) (hShift a)
    (hCompare w hw) _

/-- The supplied original physical pullback has the exact reference moment
on the actual patched translation column. Its source functional is identified
from its existing whole-region pullback; no new phase or kernel is selected. -/
theorem originalReferencePhase_scaled_actualPatch
    (S : SpatialStripTube I (M := M) δ P₀)
    (D : OriginalReferencePhase u S a₀)
    (C : SpatialStripTube I (M := M) δ P)
    (W : SpatialStripTube I (M := M) δ Q)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hδ : 0 ≤ δ) (a α : ℝ) (hα : |α| ≤ δ)
    (e : E ≃ₗᵢ[ℝ] E) (hRadius : W.radius = S.radius)
    (L : StripW1p δ Q 4 →L[ℝ] ℝ)
    (hPullback : ∀ x ∈ W.region,
      D.phase (shiftedPhysicalMap a (W.map x)) = L x)
    (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hCompare : ∀ w ∈ tsupport D.test.cutoff, ∀ r ∈ ball (0 : E) W.radius,
      S.tube (w - (a₀, 0), e r) = W.tube (w - (a, 0), r))
    (hPatch : ∀ w ∈ tsupport D.test.cutoff,
      b.toFun (w - (a, 0)) =
        (W.frame 0 (w - (a, 0))).toContinuousLinearMap.comp
          (C.frame 0 w).symm.toContinuousLinearMap)
    (v : StripW1p δ P 4)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) •
        C.frame 0 z (mfderiv IP I (stripMap u.map) z (1, 0))) :
    Real.exp (δ * |a|) * L (physicalPatchedColumn v a α hα b) =
      ∫ w, phaseColumnDensity D.test
          (fun z ↦ S.frame 0 (z - (a₀, 0))
            (mfderiv IP I (stripMap u.map) z (1, 0))) w *
        Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  have hL : L = D.test.sourceFunctional hδ a e.toContinuousLinearEquiv :=
    physicalFunctional_eq_sourceFunctional_of_reference_tube D.test S D.chart
      D.chart_source D.chart_graph a₀ hδ W a e L hRadius hCompare hPullback
  rw [hL]
  apply scaled_phase_physicalPatchedColumn_of_vector_readback v
    (fun z ↦ C.frame 0 z (mfderiv IP I (stripMap u.map) z (1, 0)))
    (fun z ↦ S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))
    hValue hδ D.test a α hα e.toContinuousLinearEquiv b
  intro z hz
  simpa only [add_sub_cancel_right] using
    originalReferencePhase_actualPatch_translation_readback S D C W i a
      e.toContinuousLinearEquiv b hCompare hPatch (z + (a, 0)) hz

/-- Negative breaking: the actual variable-frame patch has the original
normalized response with the same smooth-gauge error. The only kernel input
is its genuine physical value identity, separate from this phase theorem. -/
theorem originalReferencePhase_negative_actualPatch_error
    (S : SpatialStripTube I (M := M) δ P₀)
    (D : OriginalReferencePhase u S a₀)
    (C : SpatialStripTube I (M := M) δ P)
    (W : SpatialStripTube I (M := M) δ Q)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hδ : 0 ≤ δ) {ℓ B : ℝ} (hℓ : 0 < ℓ) (hLarge : 2 * B ≤ ℓ)
    (hSupport : ∀ w ∈ tsupport D.test.cutoff, |w.1| ≤ B)
    (e : E ≃ₗᵢ[ℝ] E) (hRadius : W.radius = S.radius)
    (L : StripW1p δ Q 4 →L[ℝ] ℝ)
    (hPullback : ∀ x ∈ W.region,
      D.phase (shiftedPhysicalMap ℓ (W.map x)) = L x)
    (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hCompare : ∀ w ∈ tsupport D.test.cutoff, ∀ r ∈ ball (0 : E) W.radius,
      S.tube (w - (a₀, 0), e r) = W.tube (w - (ℓ, 0), r))
    (hPatch : ∀ w ∈ tsupport D.test.cutoff,
      b.toFun (w - (ℓ, 0)) =
        (W.frame 0 (w - (ℓ, 0))).toContinuousLinearMap.comp
          (C.frame 0 w).symm.toContinuousLinearMap)
    (v : StripW1p δ P 4)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) •
        C.frame 0 z (mfderiv IP I (stripMap u.map) z (1, 0))) :
    |Real.exp (δ * ℓ) * L
        (physicalPatchedColumn v ℓ (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) - 1| ≤
      (δ / ℓ) * ∫ w, |phaseColumnDensity D.test
        (fun z ↦ S.frame 0 (z - (a₀, 0))
          (mfderiv IP I (stripMap u.map) z (1, 0))) w| ∂ν := by
  have hRead := originalReferencePhase_scaled_actualPatch S D C W i hδ ℓ (-δ)
    (by rw [abs_neg, abs_of_nonneg hδ]) e hRadius L hPullback b hCompare hPatch v hValue
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact referenceMoment_error_le D.test
    (fun z ↦ S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))
    (originalReferencePhase_translation_density_continuous S D i) D.normalized
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 - ℓ) ^ 2 + 1) + -δ * w.1))
    (by fun_prop)
    (fun w hw ↦ left_diagonal_phase_factor_bound δ hδ hℓ hLarge (hSupport w hw))

/-- Positive breaking retains the opposite source shift and directional
exponent. The reference density and the original physical phase remain fixed;
only the known scalar smooth-gauge discrepancy contributes to the estimate. -/
theorem originalReferencePhase_positive_actualPatch_error
    (S : SpatialStripTube I (M := M) δ P₀)
    (D : OriginalReferencePhase u S a₀)
    (C : SpatialStripTube I (M := M) δ P)
    (W : SpatialStripTube I (M := M) δ Q)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hδ : 0 ≤ δ) {ℓ B : ℝ} (hℓ : 0 < ℓ) (hLarge : 2 * B ≤ ℓ)
    (hSupport : ∀ w ∈ tsupport D.test.cutoff, |w.1| ≤ B)
    (e : E ≃ₗᵢ[ℝ] E) (hRadius : W.radius = S.radius)
    (L : StripW1p δ Q 4 →L[ℝ] ℝ)
    (hPullback : ∀ x ∈ W.region,
      D.phase (shiftedPhysicalMap (-ℓ) (W.map x)) = L x)
    (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hCompare : ∀ w ∈ tsupport D.test.cutoff, ∀ r ∈ ball (0 : E) W.radius,
      S.tube (w - (a₀, 0), e r) = W.tube (w - (-ℓ, 0), r))
    (hPatch : ∀ w ∈ tsupport D.test.cutoff,
      b.toFun (w - (-ℓ, 0)) =
        (W.frame 0 (w - (-ℓ, 0))).toContinuousLinearMap.comp
          (C.frame 0 w).symm.toContinuousLinearMap)
    (v : StripW1p δ P 4)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) •
        C.frame 0 z (mfderiv IP I (stripMap u.map) z (1, 0))) :
    |Real.exp (δ * ℓ) * L
        (physicalPatchedColumn v (-ℓ) δ (by rw [abs_of_nonneg hδ]) b) - 1| ≤
      (δ / ℓ) * ∫ w, |phaseColumnDensity D.test
        (fun z ↦ S.frame 0 (z - (a₀, 0))
          (mfderiv IP I (stripMap u.map) z (1, 0))) w| ∂ν := by
  have hRead := originalReferencePhase_scaled_actualPatch S D C W i hδ (-ℓ) δ
    (by rw [abs_of_nonneg hδ]) e hRadius L hPullback b hCompare hPatch v hValue
  rw [abs_neg, abs_of_pos hℓ] at hRead
  rw [hRead]
  change |(∫ w, phaseColumnDensity D.test
      (fun z ↦ S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0))) w *
      Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 - -ℓ) ^ 2 + 1) + δ * w.1) ∂ν) - 1| ≤ _
  simp only [sub_neg_eq_add]
  exact referenceMoment_error_le D.test
    (fun z ↦ S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))
    (originalReferencePhase_translation_density_continuous S D i) D.normalized
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 + ℓ) ^ 2 + 1) + δ * w.1))
    (by fun_prop)
    (fun w hw ↦ right_diagonal_phase_factor_bound δ hδ hℓ hLarge (hSupport w hw))

end OriginalReference

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
