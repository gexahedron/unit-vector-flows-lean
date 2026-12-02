module

public import JainFirst.Pairwise.PlaneHandleIncomingLiftHomology
import all JainFirst.Pairwise.PlaneHandle

/-! # The equatorial region as a height band

On the actual reduced surface, the union of the central patch and the
longitude exterior is exactly one height band. This scalar description
makes its lift and the polar caps open by direct coordinate inequalities.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation
local notation "νi" => horizontalTraceRotation.im

/-- The height of the outer boundary of the local patch on either meridian. -/
def traceHeightRadius : ℝ := νi / 2

theorem horizontalTraceRotation_im_sq : νi ^ 2 = 1 / 2 := by
  have hn := horizontalTraceRotation_normSq
  rw [Complex.normSq_apply, horizontalTraceRotation_re] at hn
  nlinarith

theorem traceHeightRadius_gt_quarter : 1 / 4 < traceHeightRadius := by
  have hn := horizontalTraceRotation_im_sq
  dsimp [traceHeightRadius]
  nlinarith [horizontalTraceRotation_im_pos]

theorem traceHeightRadius_lt_half : traceHeightRadius < 1 / 2 := by
  dsimp [traceHeightRadius]
  linarith [horizontalTraceRotation_im_lt_one]

theorem traceCoverLocalSource_norm_lt {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (u : traceLocalSource (1 / 2)) :
    ‖(completedLocalTrace R ν (traceLocalSourceInclusion (1 / 2) u)).2‖ < νi := by
  let p := traceLocalSourceInclusion (1 / 2) u
  have ht : |(stretchedHandleBase R p).2| < 1 / 2 := u.property.2
  by_cases htail : R < |(stretchedHandleBase R p).2|
  · have hn := completedLocalTrace_tail_normSq hR p htail
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [sq_abs (stretchedHandleBase R p).2, abs_nonneg (stretchedHandleBase R p).2,
      horizontalTraceRotation_im_sq, horizontalTraceRotation_im_pos,
      norm_nonneg (completedLocalTrace R ν p).2]
  · have hn := norm_completedLocalTrace_snd_le hR p
    have hb : |(stretchedHandleBase R p).2| ≤ R := le_of_not_gt htail
    have hi : 1 / 2 < νi := by
      have h := traceHeightRadius_gt_quarter
      dsimp [traceHeightRadius] at h
      linarith
    linarith

theorem traceCoverLocal_height_lt {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {p : planeHandle hR} (hp : p ∈ traceCoverLocal hR hsmall) :
    |(p.val.2.1 : ℝ)| < traceHeightRadius := by
  obtain ⟨u, rfl⟩ := hp
  change |(completedLocalTrace R ν (traceLocalSourceInclusion (1 / 2) u)).2.im / 2| < νi / 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    ((Complex.abs_im_le_norm _).trans_lt (traceCoverLocalSource_norm_lt hR hsmall u))

/-- A meridian exterior point below the height cutoff is already in the
actual central patch. -/
theorem traceCoverMeridian_mem_local_of_height {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p : planeHandle hR} (hp : p ∈ traceCoverMeridian hR)
    (hh : |(p.val.2.1 : ℝ)| < traceHeightRadius) : p ∈ traceCoverLocal hR hsmall := by
  rcases (mem_planeHandle_outside_core_iff hR (by linarith) hp.1).mp p.property with
      ⟨z, hz⟩ | ⟨⟨q, h⟩, he⟩
  · exact False.elim (hp.2 (by rw [← hz]; rfl))
  have hh' : |(h : ℝ)| < νi / 2 := by
    change |(p.val.2.1 : ℝ)| < νi / 2 at hh
    rwa [← he] at hh
  let w : ℂ := ((2 * (h : ℝ) : ℝ) : ℂ) * Complex.I
  have hw : ‖w‖ = 2 * |(h : ℝ)| := by
    simp [w]
  let a : annulusChartDomain := ⟨(p.val.1, w), by
    rw [mem_annulusChartDomain]
    constructor
    · have hnorm : ‖w‖ < 1 := by rw [hw]; linarith [horizontalTraceRotation_im_lt_one]
      exact (Complex.abs_im_le_norm w).trans_lt (by linarith)
    · simp [w, Real.pi_pos]⟩
  have ha : annulusChart a = p.val := by
    apply Prod.ext
    · rfl
    rw [← he]
    apply Prod.ext
    · apply Subtype.ext
      change w.im / 2 = (h : ℝ)
      simp [w]
    · change Circle.exp (Real.pi + 2 * w.re) = -1
      simpa [w] using planeHandle_circleExp_pi
  obtain ⟨v, hv⟩ := (mem_planeHandle_in_chart_iff hR (by linarith) a).mp
    (ha.symm ▸ p.property)
  have hn : 1 / 2 < ‖(completedLocalTrace R ν v).2‖ := by
    rw [hv]
    apply lt_of_not_ge
    intro hnorm
    apply hp.1
    rw [← ha]
    exact (annulusChart_mem_core_iff a).mpr hnorm
  have hnorm := completedLocalTrace_tail_normSq hR v
    (completedLocalTrace_tail_of_norm_gt hR hsmall v hn)
  rw [Complex.normSq_eq_norm_sq, hv] at hnorm
  change ‖w‖ ^ 2 = _ at hnorm
  rw [hw] at hnorm
  have ht : |(stretchedHandleBase R v).2| < 1 / 2 := by
    have hhsq : (2 * |(h : ℝ)|) ^ 2 < νi ^ 2 := by
      nlinarith [abs_nonneg (h : ℝ), horizontalTraceRotation_im_pos]
    nlinarith [horizontalTraceRotation_im_sq, sq_abs (stretchedHandleBase R v).2,
      abs_nonneg (stretchedHandleBase R v).2]
  refine ⟨⟨v.val, v.property, ht⟩, ?_⟩
  apply Subtype.ext
  exact (congrArg annulusChart (Subtype.ext hv)).trans ha

/-- The actual equatorial region is precisely the open height band. -/
theorem traceEquatorialRegion_mem_iff_height {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : planeHandle hR) :
    p ∈ traceEquatorialRegion hR hsmall ↔ |(p.val.2.1 : ℝ)| < traceHeightRadius := by
  constructor
  · rintro (hp | hp)
    · exact traceCoverLocal_height_lt hR hsmall hp
    · rw [← traceEquatorExteriorMap_range hR hsmall] at hp
      obtain ⟨x, rfl⟩ := hp
      change |(0 : ℝ)| < traceHeightRadius
      simpa using (by linarith [traceHeightRadius_gt_quarter] : 0 < traceHeightRadius)
  · intro hh
    have hp : p ∈ traceCoverLocal hR hsmall ∪ traceCoverEquator hR ∪
        traceCoverMeridian hR := by rw [traceCover_union hR hsmall]; trivial
    rcases hp with (hp | hp) | hp
    · exact Or.inl hp
    · exact Or.inr hp
    · exact Or.inl (traceCoverMeridian_mem_local_of_height hR hsmall hp hh)

end JainFirst.Pairwise.GraphTrace
