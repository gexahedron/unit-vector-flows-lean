module

public import JainFirst.Pairwise.PlaneHandleEndSets

/-!
# Horizontal cylindrical ends of the reduced plane handle

The bounded interval in the retained coordinate has bounded planar projection.
Outside a real strip, the incoming products and outgoing smoothing are exact.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

local notation "A" => (ℂ × (heightDomain × Circle))
local notation "ν" => horizontalTraceRotation
local notation "νi" => horizontalTraceRotation.im

private theorem localTrace_transition_re_bounded {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ a : localAnnularTraceSource hR,
      (ν⁻¹ * (localAnnularTrace hR a).1).re ∈ Icc (-5 * R) (5 * R) →
        |(localAnnularTrace hR a).1.re| ≤ C := by
  let M := Real.pi / 2 + 2
  let K : Set TraceBase := Icc (-5 * R) (5 * R) ×ˢ Icc (-M) M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcompact := (stretchedHandleBase_isProperMap hR).isCompact_preimage hK
  have hcontinuous : Continuous (fun a : completedTraceDomain =>
      (completedLocalTrace R ν a).1.re) :=
    Complex.continuous_re.comp (contMDiff_completedLocalTrace hR ν).continuous.fst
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
  change |(completedLocalTrace R ν a.val).1.re| ≤ C
  simpa only [Real.norm_eq_abs] using hC a.val ha

private theorem planeHandle_transition_re_bounded {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ p : A, p ∈ planeHandle hR →
      (ν⁻¹ * p.1).re ∈ Icc (-5 * R) (5 * R) → |p.1.re| ≤ C := by
  obtain ⟨C₀, h₀⟩ := localTrace_transition_re_bounded hR
  have arcBound (κ : ℝ) : ∃ C : ℝ, ∀ q ∈ Icc (-5 * R) (5 * R),
      |(horizontalPlanarArc R κ ν q).re| ≤ C := by
    have hc := Complex.continuous_re.comp (contDiff_horizontalPlanarArc hR κ ν).continuous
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

private theorem exists_incoming_parameter {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ + 1)
    (z : ℂ) (hx : z.re < -(10 * R * νi)) (hy : z.im = 4 * R * (κ + 1) * νi) :
    ∃ q, 5 * R < q ∧ z = horizontalPlanarArc R κ ν q := by
  let q := (-z.re / νi + 4 * R * (κ + 1)) / 2
  have hd : 10 * R < -z.re / νi :=
    (lt_div_iff₀ horizontalTraceRotation_im_pos).mpr (by linarith)
  have hq : 5 * R < q := by
    dsimp [q]
    linarith [mul_nonneg (show 0 ≤ 4 * R by positivity) hκ]
  refine ⟨q, hq, ?_⟩
  rw [horizontalPlanarArc_incoming_coordinates hR κ horizontalTraceRotation_re q hq]
  apply Complex.ext
  · change z.re = -νi * (2 * q - 4 * R * (κ + 1))
    dsimp [q]
    field_simp [horizontalTraceRotation_im_pos.ne']
    ring
  · exact hy

private theorem exists_outgoing_parameter {R : ℝ} (hR : 0 < R)
    (z : ℂ) (hx : 6 * R * νi < z.re) (hy : z.im = -4 * R * νi) :
    ∃ q, q < -5 * R ∧ z = horizontalPlanarArc R 1 ν q := by
  let q := (-z.re / νi - 4 * R) / 2
  have hd : -z.re / νi < -6 * R :=
    (div_lt_iff₀ horizontalTraceRotation_im_pos).mpr (by linarith)
  have hq : q < -5 * R := by dsimp [q]; linarith
  refine ⟨q, hq, ?_⟩
  rw [horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hq]
  apply Complex.ext
  · change z.re = -νi * (2 * q + 4 * R)
    dsimp [q]
    field_simp [horizontalTraceRotation_im_pos.ne']
    ring
  · exact hy

/-- In the actual real planar coordinate, the two incoming ends are the
equator and meridian products and the outgoing end is the smoothed arc product. -/
theorem planeHandle_cylindrical_ends {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p : A, p.1.re < -C → (p ∈ planeHandle hR ↔
        (p.1.im = 0 ∧ p.2 ∈ range surgeryEquator) ∨
        (p.1.im = 8 * R * νi ∧ p.2 ∈ range surgeryMeridian))) ∧
      (∀ p : A, C < p.1.re → (p ∈ planeHandle hR ↔
        p.1.im = -4 * R * νi ∧ p.2 ∈ smoothedSurgeryArc R)) := by
  obtain ⟨M, hM⟩ := planeHandle_transition_re_bounded hR
  let C := max M (10 * R * νi) + 1
  have hCM : M < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hCR : 10 * R * νi < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hpositive : 0 < R * νi := mul_pos hR horizontalTraceRotation_im_pos
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_, ?_⟩
  · intro p hleft
    constructor
    · intro hp
      let q := (ν⁻¹ * p.1).re
      have hq : 5 * R < q := by
        by_contra! hq
        by_cases hout : q < -5 * R
        · have hz := ((planeHandle_mem_before hR hsmall p rfl hout).mp hp).1
          have hr := horizontalPlanarArc_outgoing_right hR 1 horizontalTraceRotation_re
            horizontalTraceRotation_im_pos q hout
          rw [← hz] at hr
          linarith
        · have hr := (abs_le.mp (hM p hp ⟨le_of_not_gt hout, hq⟩)).1
          linarith
      rcases (planeHandle_mem_after hR hsmall p rfl hq).mp hp with ⟨hz, hf⟩ | ⟨hz, hf⟩
      · refine Or.inl ⟨?_, hf⟩
        rw [hz, horizontalPlanarArc_incoming_coordinates hR (-1) horizontalTraceRotation_re q hq]
        norm_num
      · refine Or.inr ⟨?_, hf⟩
        rw [hz, horizontalPlanarArc_incoming_coordinates hR 1 horizontalTraceRotation_re q hq]
        change 4 * R * (1 + 1) * νi = 8 * R * νi
        ring
    · rintro (⟨hy, hf⟩ | ⟨hy, hf⟩)
      · obtain ⟨q, hq, hz⟩ := exists_incoming_parameter (κ := -1) hR (by norm_num)
          p.1 (by linarith) (by simpa using hy)
        have hb : (ν⁻¹ * p.1).re = q := by
          rw [hz, horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero q]
        exact (planeHandle_mem_after hR hsmall p hb hq).mpr (Or.inl ⟨hz, hf⟩)
      · have hy' : p.1.im = 4 * R * (1 + 1) * νi := hy.trans (by ring)
        obtain ⟨q, hq, hz⟩ := exists_incoming_parameter (κ := 1) hR (by norm_num)
          p.1 (by linarith) hy'
        have hb : (ν⁻¹ * p.1).re = q := by
          rw [hz, horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero q]
        exact (planeHandle_mem_after hR hsmall p hb hq).mpr (Or.inr ⟨hz, hf⟩)
  · intro p hright
    constructor
    · intro hp
      let q := (ν⁻¹ * p.1).re
      have hq : q < -5 * R := by
        by_contra! hq
        by_cases hin : 5 * R < q
        · rcases (planeHandle_mem_after hR hsmall p rfl hin).mp hp with ⟨hz, _⟩ | ⟨hz, _⟩
          · have hr := horizontalPlanarArc_incoming_left hR (-1) (by norm_num)
              horizontalTraceRotation_re horizontalTraceRotation_im_pos q hin
            rw [← hz] at hr
            linarith
          · have hr := horizontalPlanarArc_incoming_left hR 1 (by norm_num)
              horizontalTraceRotation_re horizontalTraceRotation_im_pos q hin
            rw [← hz] at hr
            linarith
        · have hr := (abs_le.mp (hM p hp ⟨hq, le_of_not_gt hin⟩)).2
          linarith
      obtain ⟨hz, hf⟩ := (planeHandle_mem_before hR hsmall p rfl hq).mp hp
      refine ⟨?_, hf⟩
      rw [hz, horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hq]
    · rintro ⟨hy, hf⟩
      obtain ⟨q, hq, hz⟩ := exists_outgoing_parameter hR p.1 (by linarith) hy
      have hb : (ν⁻¹ * p.1).re = q := by
        rw [hz, horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero q]
      exact (planeHandle_mem_before hR hsmall p hb hq).mpr ⟨hz, hf⟩

end JainFirst.Pairwise.GraphTrace
