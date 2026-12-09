module

public import JainFirst.Pairwise.NativeRoundedSurgeryHandle
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The closed semicircle selecting the actual surgery trace from its smooth double. -/
def roundedTraceSource : Set (ℝ × Circle) := {p | 0 ≤ (p.2 : ℂ).re}

theorem isClosed_roundedTraceSource : IsClosed roundedTraceSource := by
  apply isClosed_le continuous_const
  fun_prop

/-- The complete, proper, rounded surgery trace, including its outgoing boundary. -/
def roundedSurgeryTrace (R : ℝ) (ν : ℂ) (p : roundedTraceSource) : ℂ × ℂ :=
  rotatedRoundedHandle R ν p

theorem roundedSurgeryTrace_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (roundedSurgeryTrace R ν) :=
  (rotatedRoundedHandle_isClosedEmbedding hR hν).comp
    isClosed_roundedTraceSource.isClosedEmbedding_subtypeVal

theorem roundedSurgeryTrace_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (roundedSurgeryTrace R ν) :=
  (roundedSurgeryTrace_isClosedEmbedding hR hν).isProperMap

/-- The base coordinates of either outgoing collar, read on the entire source. -/
def roundedHandleBase (R : ℝ) (p : ℝ × Circle) : TraceBase :=
  ((p.2 : ℂ).re * scaled R p.1, (p.2 : ℂ).im * p.1)

theorem continuous_roundedHandleBase (R : ℝ) : Continuous (roundedHandleBase R) := by
  have hF := (contDiff_scaled R).continuous
  unfold roundedHandleBase
  fun_prop

/-- The two retained coordinates control the entire longitudinal parameter.
This estimate is global and has no separate collar or exterior case. -/
theorem roundedHandleBase_time_bound {R : ℝ} (hR : 0 < R) (p : ℝ × Circle) :
    |p.1| ≤ |(roundedHandleBase R p).1| + |(roundedHandleBase R p).2| := by
  have hc : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe p.2
  have hs : 1 ≤ |(p.2 : ℂ).re| + |(p.2 : ℂ).im| := by
    nlinarith [sq_abs (p.2 : ℂ).re, sq_abs (p.2 : ℂ).im,
      abs_nonneg (p.2 : ℂ).re, abs_nonneg (p.2 : ℂ).im,
      mul_nonneg (abs_nonneg (p.2 : ℂ).re) (abs_nonneg (p.2 : ℂ).im)]
  simp only [roundedHandleBase, abs_mul, abs_of_pos (scaled_pos hR p.1)]
  nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg p.1),
    mul_le_mul_of_nonneg_left (abs_le_scaled hR p.1) (abs_nonneg (p.2 : ℂ).re)]

/-- The fixed base map is proper. All later deformations that retain these
literal coordinates inherit properness by composition. -/
theorem roundedHandleBase_isProperMap {R : ℝ} (hR : 0 < R) :
    IsProperMap (roundedHandleBase R) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_roundedHandleBase R, ?_⟩
  intro K hK
  have hb : Continuous (fun z : TraceBase => |z.1| + |z.2|) :=
    continuous_fst.abs.add continuous_snd.abs
  obtain ⟨C, hC⟩ := (hK.image hb).isBounded.exists_norm_le
  apply (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set Circle))).of_isClosed_subset
    (hK.isClosed.preimage (continuous_roundedHandleBase R))
  intro p hp
  have hc := hC (|(roundedHandleBase R p).1| + |(roundedHandleBase R p).2|)
    ⟨roundedHandleBase R p, hp, rfl⟩
  have ht : |p.1| ≤ C := (roundedHandleBase_time_bound hR p).trans
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc))
  exact ⟨abs_le.mp ht, mem_univ p.2⟩

private theorem circle_real_root (c : Circle) : radialRoot (c : ℂ).re = |(c : ℂ).im| := by
  have hc : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe c
  rw [radialRoot, show 1 - (c : ℂ).re ^ 2 = (c : ℂ).im ^ 2 by linarith,
    Real.sqrt_sq_eq_abs]

/-- Every point of the source lies on one of the two literal radial-circle graphs. -/
theorem exists_handle_collar_sign (c : Circle) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ (c : ℂ).im = σ * radialRoot (c : ℂ).re := by
  by_cases hc : 0 ≤ (c : ℂ).im
  · exact ⟨1, by norm_num, by rw [one_mul, circle_real_root, abs_of_nonneg hc]⟩
  · exact ⟨-1, by norm_num, by rw [circle_real_root, abs_of_neg (lt_of_not_ge hc)]; ring⟩

/-- The actual inverse chart recovers the original longitudinal parameter. -/
theorem graphTau_roundedHandleBase {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : ℝ × Circle)
    (hs : (p.2 : ℂ).im = σ * radialRoot (p.2 : ℂ).re)
    (hq : |(roundedHandleBase R p).1| < R / 4) :
    graphTau (scaled R) σ (roundedHandleBase R p) = p.1 := by
  have hn : scaled R p.1 ≠ 0 := (scaled_pos hR p.1).ne'
  have he : signedGraphPoint σ (roundedHandleBase R p) =
      ((roundedHandleBase R p).1,
        graphCoordinate (roundedHandleBase R p).1 (scaled R) p.1) := by
    apply Prod.ext
    · rfl
    · simp only [signedGraphPoint, roundedHandleBase, graphCoordinate, mul_div_cancel_right₀ (p.2 : ℂ).re hn]
      rw [hs]
      change σ * (σ * radialRoot (p.2 : ℂ).re * p.1) = p.1 * radialRoot (p.2 : ℂ).re
      linear_combination (p.1 * radialRoot (p.2 : ℂ).re) * hσ
  rw [graphTau, he]
  exact graphInverse_graphCoordinate (by positivity : 0 < R / 2) (scaled_lower hR)
    (by linarith) (abs_le_scaled hR) (deriv_scaled_abs_le_one hR)
    ((contDiff_scaled R).differentiable (by simp)) p.1

theorem graphR_roundedHandleBase {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : ℝ × Circle)
    (hs : (p.2 : ℂ).im = σ * radialRoot (p.2 : ℂ).re)
    (hq : |(roundedHandleBase R p).1| < R / 4) :
    graphR (scaled R) σ (roundedHandleBase R p) = (p.2 : ℂ).re := by
  have ht := graphTau_roundedHandleBase hR σ hσ p hs hq
  change (roundedHandleBase R p).1 /
    scaled R (graphTau (scaled R) σ (roundedHandleBase R p)) = _
  rw [ht]
  exact mul_div_cancel_right₀ (p.2 : ℂ).re (scaled_pos hR p.1).ne'

/-- Exact attachment of both native collars to the same global rounded handle. -/
theorem nativeFlattenedCollar_at_start_eq_handle {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (p : ℝ × Circle)
    (hs : (p.2 : ℂ).im = σ * radialRoot (p.2 : ℂ).re)
    (hq : |(roundedHandleBase R p).1| < R / 4) :
    nativeFlattenedCollar R σ 0 ν ⟨roundedHandleBase R p, hq⟩ =
      rotatedRoundedHandle R ν p := by
  rw [nativeFlattenedCollar_at_start hR σ hσ ν,
    graphTau_roundedHandleBase hR σ hσ p hs hq,
    graphR_roundedHandleBase hR σ hσ p hs hq]
  apply Prod.ext
  · simp only [roundedComplexTraceCollar, rotatedRoundedHandle, roundedHandle]
    ring
  · simp only [roundedComplexTraceCollar, rotatedRoundedHandle, roundedHandle, hs]
    push_cast
    ring

/-- The whole deformation, not merely its time-zero slice, agrees with the global
rounded handle on the open collar overlap. -/
theorem nativeFlattenedCollar_eq_handle_on_overlap {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (v : ℝ) (p : ℝ × Circle)
    (hs : (p.2 : ℂ).im = σ * radialRoot (p.2 : ℂ).re)
    (hq : |(roundedHandleBase R p).1| < R / 4)
    (ho : R / 8 < |(roundedHandleBase R p).1|) :
    nativeFlattenedCollar R σ v ν ⟨roundedHandleBase R p, hq⟩ =
      rotatedRoundedHandle R ν p := by
  rw [nativeFlattenedCollar_rounded_overlap hR σ hσ v ν _ ho,
    graphTau_roundedHandleBase hR σ hσ p hs hq,
    graphR_roundedHandleBase hR σ hσ p hs hq]
  apply Prod.ext
  · simp only [roundedComplexTraceCollar, rotatedRoundedHandle, roundedHandle]
    ring
  · simp only [roundedComplexTraceCollar, rotatedRoundedHandle, roundedHandle, hs]
    push_cast
    ring

/-- Every point of the global handle with small outgoing coordinate is covered
by one of the two verified collars, with its exact base coordinates. -/
theorem roundedHandle_small_coordinate_is_in_collar {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hq : |(roundedHandleBase R p).1| < R / 4) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧
      nativeFlattenedCollar R σ 0 ν ⟨roundedHandleBase R p, hq⟩ =
        rotatedRoundedHandle R ν p := by
  obtain ⟨σ, hσ, hs⟩ := exists_handle_collar_sign p.2
  exact ⟨σ, hσ, nativeFlattenedCollar_at_start_eq_handle hR σ hσ ν p hs hq⟩

/-- The boundary of the semicircle trace is exactly the two displayed smoothed curves. -/
theorem roundedHandle_on_boundary (R : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hc : (p.2 : ℂ).re = 0) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ rotatedRoundedHandle R ν p =
      (0, (σ : ℂ) * ν * ((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ))) := by
  obtain ⟨σ, hσ, hs⟩ := exists_handle_collar_sign p.2
  have hi : (p.2 : ℂ).im = σ := by simpa [hc, radialRoot] using hs
  refine ⟨σ, hσ, ?_⟩
  simp only [rotatedRoundedHandle, roundedHandle, hc, hi, Complex.ofReal_zero, mul_zero]
  congr 1
  ring

end JainFirst.Pairwise.GraphTrace
