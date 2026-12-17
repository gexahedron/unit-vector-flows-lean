module

public import JainFirst.Pairwise.PlaneHandleCylinders

/-!
# A bounded planar height for the reduced trace

The transition region has compact retained coordinates. Together with the exact
horizontal rays, this bounds the entire imaginary planar projection.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

local notation "A" => (ℂ × (heightDomain × Circle))
local notation "ν" => horizontalTraceRotation
local notation "νi" => horizontalTraceRotation.im

private theorem localTrace_transition_im_bounded {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ a : localAnnularTraceSource hR,
      (ν⁻¹ * (localAnnularTrace hR a).1).re ∈ Icc (-5 * R) (5 * R) →
        |(localAnnularTrace hR a).1.im| ≤ C := by
  let M := Real.pi / 2 + 2
  let K : Set TraceBase := Icc (-5 * R) (5 * R) ×ˢ Icc (-M) M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcompact := (stretchedHandleBase_isProperMap hR).isCompact_preimage hK
  have hcontinuous : Continuous (fun a : completedTraceDomain =>
      (completedLocalTrace R ν a).1.im) :=
    Complex.continuous_im.comp (contMDiff_completedLocalTrace hR ν).continuous.fst
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hcontinuous.continuousOn
  refine ⟨C, fun a hq => ?_⟩
  let w := (completedLocalTrace R ν a.val).2
  have hw : |w.im| < 2 ∧ |w.re| < Real.pi / 2 := a.property
  have hnorm : ‖ν‖ = 1 := by
    have h := horizontalTraceRotation_normSq
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg ν]
  have hwidth : |(ν⁻¹ * w).im| ≤ M := by
    calc
      _ ≤ ‖ν⁻¹ * w‖ := Complex.abs_im_le_norm _
      _ = ‖w‖ := by rw [norm_mul, norm_inv, hnorm, inv_one, one_mul]
      _ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ M := by dsimp [M]; linarith [hw.1, hw.2]
  have hbase := handleAmbientBase_completedHandle R horizontalTraceRotation_ne_zero a.val.val
  have ha : stretchedHandleBase R a.val ∈ K := by
    rw [← hbase]
    change (ν⁻¹ * (completedLocalTrace R ν a.val).1).re ∈ Icc (-5 * R) (5 * R) ∧
      -(ν⁻¹ * w).im ∈ Icc (-M) M
    exact ⟨hq, abs_le.mp (by simpa only [abs_neg] using hwidth)⟩
  change |(completedLocalTrace R ν a.val).1.im| ≤ C
  simpa only [Real.norm_eq_abs] using hC a.val ha

private theorem planeHandle_transition_im_bounded {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ p : A, p ∈ planeHandle hR →
      (ν⁻¹ * p.1).re ∈ Icc (-5 * R) (5 * R) → |p.1.im| ≤ C := by
  obtain ⟨C₀, h₀⟩ := localTrace_transition_im_bounded hR
  have arcBound (κ : ℝ) : ∃ C : ℝ, ∀ q ∈ Icc (-5 * R) (5 * R),
      |(horizontalPlanarArc R κ ν q).im| ≤ C := by
    have hc := Complex.continuous_im.comp (contDiff_horizontalPlanarArc hR κ ν).continuous
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C₁, h₁⟩ := arcBound (-1)
  obtain ⟨C₂, h₂⟩ := arcBound 1
  refine ⟨max C₀ (max C₁ C₂), fun p hp hq => ?_⟩
  rcases hp with ⟨a, rfl⟩ | ⟨⟨⟨q, c⟩, rfl⟩ | ⟨⟨q, h⟩, rfl⟩, _⟩
  · exact (h₀ a hq).trans (le_max_left _ _)
  · change (ν⁻¹ * horizontalPlanarArc R (-1) ν q).re ∈ Icc (-5 * R) (5 * R) at hq
    rw [horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero q] at hq
    exact (h₁ q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
  · change (ν⁻¹ * horizontalPlanarArc R 1 ν q).re ∈ Icc (-5 * R) (5 * R) at hq
    rw [horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero q] at hq
    exact (h₂ q hq).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The entire reduced cobordism lies in one bounded horizontal band. -/
theorem planeHandle_planar_im_bounded {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : A, p ∈ planeHandle hR → |p.1.im| ≤ B := by
  obtain ⟨C, hC⟩ := planeHandle_transition_im_bounded hR
  let B := max C (8 * R * νi) + 1
  have hi : 0 < νi := horizontalTraceRotation_im_pos
  have hpos : 0 < R * νi := mul_pos hR horizontalTraceRotation_im_pos
  have hCB : C < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hRB : 8 * R * νi < B := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨B, by linarith, fun p hp => ?_⟩
  let q := (ν⁻¹ * p.1).re
  by_cases hout : q < -5 * R
  · obtain ⟨hz, _⟩ := (planeHandle_mem_before hR hsmall p rfl hout).mp hp
    rw [hz, horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hout]
    change |-4 * R * νi| ≤ B
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  by_cases hin : 5 * R < q
  · rcases (planeHandle_mem_after hR hsmall p rfl hin).mp hp with ⟨hz, _⟩ | ⟨hz, _⟩
    · rw [hz, horizontalPlanarArc_incoming_coordinates hR (-1) horizontalTraceRotation_re q hin]
      change |4 * R * (-1 + 1) * νi| ≤ B
      simpa using (show 0 ≤ B by linarith)
    · rw [hz, horizontalPlanarArc_incoming_coordinates hR 1 horizontalTraceRotation_re q hin]
      change |4 * R * (1 + 1) * νi| ≤ B
      rw [abs_of_nonneg (by positivity)]
      linarith
  exact (hC p hp ⟨le_of_not_gt hout, le_of_not_gt hin⟩).trans hCB.le

/-- The polar product's planar factor lies in a bounded horizontal band too. -/
theorem horizontalPlanarSphereArc_im_bounded {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, |(horizontalPlanarArc R 1 ν q).im| ≤ B := by
  have hc := Complex.continuous_im.comp (contDiff_horizontalPlanarArc hR 1 ν).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn _ (Icc (-5 * R) (5 * R)))
  let B := max C (8 * R * νi) + 1
  have hi : 0 < νi := horizontalTraceRotation_im_pos
  have hpos : 0 < R * νi := mul_pos hR hi
  have hCB : C < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hRB : 8 * R * νi < B := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨B, by linarith, fun q => ?_⟩
  by_cases hout : q < -5 * R
  · rw [horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hout]
    change |-4 * R * νi| ≤ B
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  by_cases hin : 5 * R < q
  · rw [horizontalPlanarArc_incoming_coordinates hR 1 horizontalTraceRotation_re q hin]
    change |4 * R * (1 + 1) * νi| ≤ B
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h := hC q ⟨le_of_not_gt hout, le_of_not_gt hin⟩
  have h' : |(horizontalPlanarArc R 1 ν q).im| ≤ C := by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using h
  exact h'.trans hCB.le

end JainFirst.Pairwise.GraphTrace
