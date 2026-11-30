module

public import JainFirst.NativeInterface.V2.OneNodeNodalEnds
import all JainFirst.NativeInterface.V2.OneNodeNodalEnds
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripPerturbations

/-! The second root input uses the same transverse time as the fixed child output. -/

open Complex Function Metric Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

private def secondNeckIndex : Fin 2 → Fin 3 := ![0, 2]

private theorem secondNeckIndex_strictMono : StrictMono secondNeckIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [secondNeckIndex]

/-- The auxiliary strip with the second input mark and the original output mark. -/
def oneNodeSecondNeckDomain : PolygonDomain 1 where
  angle i := normalizedTriangle.angle (secondNeckIndex i)
  angle_nonneg i := normalizedTriangle.angle_nonneg (secondNeckIndex i)
  angle_lt i := normalizedTriangle.angle_lt (secondNeckIndex i)
  ordered := normalizedTriangle.ordered.comp secondNeckIndex_strictMono

private theorem secondNeck_puncture (i : Fin 2) :
    oneNodeSecondNeckDomain.puncture i = normalizedTriangle.puncture (secondNeckIndex i) := by
  unfold oneNodeSecondNeckDomain PolygonDomain.puncture
  rfl

theorem oneNodeSecondNeckDomain_puncture_zero : oneNodeSecondNeckDomain.puncture 0 = 1 :=
  (secondNeck_puncture 0).trans triangle_puncture_0

theorem oneNodeSecondNeckDomain_puncture_one :
    oneNodeSecondNeckDomain.puncture 1 = normalizedTriangle.puncture 2 :=
  secondNeck_puncture 1

theorem oneNodeTriangle_surface_subset_secondNeck :
    normalizedTriangle.surface ⊆ oneNodeSecondNeckDomain.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨secondNeckIndex i, (secondNeck_puncture i).symm.trans hi⟩

/-- The Cayley coordinate recentered at the second root input. -/
def oneNodeSecondRootCoordinate (z : ℂ) : ℂ :=
  oneNodeRootCoordinate z - (oneNodeCayleyGap : ℂ)

theorem oneNodeSecondRootCoordinate_apply (z : ℂ) :
    oneNodeSecondRootCoordinate z = oneNodeRootCoordinate z - (oneNodeCayleyGap : ℂ) := by
  unfold oneNodeSecondRootCoordinate
  rfl

private theorem secondRootCoordinate_center (z : ℂ) :
    oneNodeSecondRootCoordinate z = inverseCayley z - (b : ℂ) := by
  unfold oneNodeSecondRootCoordinate oneNodeCayleyGap oneNodeRootCoordinate realOffset separation
  push_cast
  ring

/-- The shared transverse time in the second input coordinates. -/
def oneNodeSecondNeckTime : ℂ → ℝ := unaryTime oneNodeSecondNeckDomain

/-- The common nodal perturbation in the second input coordinates. -/
def oneNodeSecondNeckForm {M : Type} (H : ℝ × M → ℝ) (z v : ℂ) (x : M) : ℝ :=
  fderiv ℝ oneNodeSecondNeckTime z v * H (oneNodeSecondNeckTime z, x)

/-- Affine splice from the first neck to the second root input before normalization. -/
def oneNodeSecondNeckGauge (s : ℝ) (hs : 0 < s) : DiscAutomorphism :=
  (oneNodeChildGauge s hs).trans (translateDisc separation)

private theorem translateDisc_toCayley (r : ℝ) {w : ℂ} (hw : 0 ≤ w.im) :
    (translateDisc r).toFun (cayley w) = cayley (w + (r : ℂ)) := by
  unfold cayley
  exact translateDisc_cayley r hw

private theorem translateDisc_realCayley (r t : ℝ) :
    (translateDisc r).toFun (realCayley t) = realCayley (t + r) := by
  unfold realCayley
  rw [ofReal_add]
  exact translateDisc_toCayley r (by simp)

theorem oneNodeSecondNeckGauge_punctures (s : ℝ) (hs : 0 < s) (i : Fin 2) :
    (oneNodeSecondNeckGauge s hs).toFun (oneNodeNeckDomain.puncture i) =
      oneNodeSecondNeckDomain.puncture i := by
  change (translateDisc separation).toFun ((oneNodeChildGauge s hs).toFun (oneNodeNeckDomain.puncture i)) = _
  rw [oneNodeChildGauge_fixes_neck_marks s hs i]
  fin_cases i
  · change (translateDisc separation).toFun (oneNodeNeckDomain.puncture 0) =
      oneNodeSecondNeckDomain.puncture 0
    rw [oneNodeNeck_puncture_zero, oneNodeSecondNeckDomain_puncture_zero, translateDisc_one]
  · change (translateDisc separation).toFun (oneNodeNeckDomain.puncture 1) =
      oneNodeSecondNeckDomain.puncture 1
    rw [oneNodeNeck_puncture_one, oneNodeSecondNeckDomain_puncture_one,
      triangle_puncture_1, triangle_puncture_2, translateDisc_realCayley]
    congr 1
    unfold separation
    ring

theorem oneNodeSecondNeckGauge_offset (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc)
    (h1 : z ≠ 1) :
    oneNodeSecondRootCoordinate ((oneNodeSecondNeckGauge s hs).toFun z) =
      (s : ℂ) * oneNodeRootCoordinate z := by
  have hw := affine_im_nonneg a hs.le (inverseCayley_im_nonneg hz h1)
  have hI : 0 ≤ ((a : ℂ) + (s : ℂ) * (inverseCayley z - a) + (separation : ℂ)).im := by
    simpa using hw
  rw [secondRootCoordinate_center]
  change inverseCayley ((translateDisc separation).toFun ((oneNodeChildGauge s hs).toFun z)) - (b : ℂ) = _
  rw [childGauge_apply s hs hz h1, translateDisc_toCayley separation hw, inverseCayley_cayley hI]
  unfold oneNodeRootCoordinate realOffset separation
  push_cast
  ring

/-- Under the affine splice, the second root sees exactly the child's common
nodal one-form, including at the closed-disc boundary. -/
theorem oneNodeSecondNeckForm_crossGauge {M : Type} (H : ℝ × M → ℝ) (s : ℝ) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) (v : ℂ) (x : M) :
    oneNodeSecondNeckForm H ((oneNodeSecondNeckGauge s hs).toFun z)
      (fderivWithin ℝ (oneNodeSecondNeckGauge s hs).toFun closedDisc z v) x =
      oneNodeNeckForm H z v x := by
  unfold oneNodeSecondNeckForm oneNodeNeckForm oneNodeSecondNeckTime oneNodeNeckTime
  rw [unaryTime_differential_automorphism _ _ _ (oneNodeSecondNeckGauge_punctures s hs) hz v,
    unaryTime_automorphism _ _ _ (oneNodeSecondNeckGauge_punctures s hs) hz]

private def secondChartGauge : DiscAutomorphism :=
  oneNodeSecondNeckGauge (1 / 4) (by norm_num)

private theorem secondChart_puncture :
    secondChartGauge.toFun (normalizedTriangle.puncture 1) = normalizedTriangle.puncture 2 := by
  rw [← oneNodeNeck_puncture_one, ← oneNodeSecondNeckDomain_puncture_one]
  exact oneNodeSecondNeckGauge_punctures _ _ 1

private def secondSource : ℝ × ℝ → ℂ :=
  secondChartGauge.toFun ∘ (oneNodeNodalChart 1).toFun

private theorem secondSource_mem_neck {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    secondSource q ∈ oneNodeSecondNeckDomain.surface :=
  oneNodeNeckDomain.mapsTo_surface_of_punctures secondChartGauge
    (oneNodeSecondNeckGauge_punctures _ _) (oneNodeTriangle_surface_subset_neck
      ((oneNodeNodalChart 1).mapsTo_surface hq))

private theorem secondSource_ne_one {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    secondSource q ≠ 1 := by
  intro h
  exact (secondSource_mem_neck hq).2 ⟨0, oneNodeSecondNeckDomain_puncture_zero.trans h.symm⟩

private theorem secondSource_offset_norm {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    ‖oneNodeSecondRootCoordinate (secondSource q)‖ =
      (1 / 4) * ‖oneNodeRootCoordinate ((oneNodeNodalChart 1).toFun q)‖ := by
  have hz := (oneNodeNodalChart 1).mapsTo_surface hq
  unfold secondSource secondChartGauge
  rw [Function.comp_apply, oneNodeSecondNeckGauge_offset _ _ hz.1 (contour_ne_one hz),
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

private theorem secondSource_dist {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    dist (secondSource q) (normalizedTriangle.puncture 2) ≤ triangleRadius / 4 := by
  have hsrc : ‖oneNodeRootCoordinate ((oneNodeNodalChart 1).toFun q)‖ ≤ triangleRadius / 2 := by
    rw [← oneNodeCayleyOffset_eq_rootCoordinate, oneNodeNodalChart_toFun]
    exact (nodalInput_offset hq).trans (by simp [nodalScale])
  have hn : ‖oneNodeSecondRootCoordinate (secondSource q)‖ ≤ triangleRadius / 8 := by
    rw [secondSource_offset_norm hq]
    linarith
  have hnorm := centered_norm_mul b (secondSource_ne_one hq)
  rw [← secondRootCoordinate_center, ← triangle_puncture_2] at hnorm
  calc
    dist (secondSource q) (normalizedTriangle.puncture 2) ≤
        ‖(b : ℂ) + I‖ * dist (secondSource q) (normalizedTriangle.puncture 2) := by
      simpa using mul_le_mul_of_nonneg_right (one_le_norm_real_add_I b) dist_nonneg
    _ = ‖oneNodeSecondRootCoordinate (secondSource q)‖ * ‖1 - secondSource q‖ := hnorm.symm
    _ ≤ (triangleRadius / 8) * 2 := mul_le_mul hn (norm_one_sub_le_two (secondSource_mem_neck hq).1)
      (norm_nonneg _) (by positivity [triangleRadius_pos])
    _ = triangleRadius / 4 := by ring

private theorem secondSource_mapsTo_outerCollar :
    MapsTo secondSource (endHalfStrip false) (oneNodeOuterCollar 2) := by
  intro q hq
  exact ⟨mem_closedBall.mpr ((secondSource_dist hq).trans (by linarith [triangleRadius_pos])),
    (secondSource_mem_neck hq).1⟩

private theorem secondSource_mapsTo_triangle :
    MapsTo secondSource (endHalfStrip false) normalizedTriangle.surface := by
  intro q hq
  have hz := secondSource_mem_neck hq
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hz.2 ⟨0, (secondNeck_puncture 0).trans hi⟩
  · have hdist := oneNodeOuterCollar_dist_other_mark (by decide : (2 : Fin 3) ≠ 1)
      (secondSource_mapsTo_outerCollar hq)
    change normalizedTriangle.puncture 1 = secondSource q at hi
    rw [hi, dist_self] at hdist
    linarith [triangleRadius_pos]
  · exact hz.2 ⟨1, (secondNeck_puncture 1).trans hi⟩

/-- A genuine second-input half-strip in the common output gauge. -/
def oneNodeSecondNodalChart : StripLikeEnd normalizedTriangle 2 :=
  (oneNodeNodalChart 1).transportMarked secondChartGauge secondChart_puncture
    (by decide) secondSource_mapsTo_triangle

private theorem secondNodalChart_toFun : oneNodeSecondNodalChart.toFun = secondSource := by
  funext q
  rw [oneNodeSecondNodalChart, StripLikeEnd.transportMarked_apply]
  rfl

theorem oneNodeSecondNodalChart_mapsTo_outerCollar :
    MapsTo oneNodeSecondNodalChart.toFun (endHalfStrip false) (oneNodeOuterCollar 2) := by
  rw [secondNodalChart_toFun]
  exact secondSource_mapsTo_outerCollar

theorem oneNodeSecondNodalChart_plateau {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    ‖oneNodeSecondRootCoordinate (oneNodeSecondNodalChart.toFun q)‖ ≤ oneNodeCayleyGap / 8 := by
  rw [secondNodalChart_toFun, secondSource_offset_norm hq]
  linarith [oneNodeNodalChart_root_plateau hq]

theorem oneNodeSecondNodalChart_time {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    oneNodeSecondNeckTime (oneNodeSecondNodalChart.toFun q) = q.2 := by
  have hz := oneNodeTriangle_surface_subset_neck ((oneNodeNodalChart 1).mapsTo_surface hq)
  rw [secondNodalChart_toFun, secondSource, Function.comp_apply, secondChartGauge, oneNodeSecondNeckTime,
    unaryTime_automorphism _ _ _ (oneNodeSecondNeckGauge_punctures _ _) hz]
  exact oneNodeNodalChart_time 1 hq

/-- Exact cylindrical Hamiltonian expression on the second input chart. -/
theorem oneNodeSecondNodalChart_form {M : Type} (H : ℝ × M → ℝ) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip false) (v : ℝ × ℝ) (x : M) :
    oneNodeSecondNeckForm H (oneNodeSecondNodalChart.toFun q)
      (fderivWithin ℝ oneNodeSecondNodalChart.toFun (endHalfStrip false) q v) x =
      v.2 * H (q.2, x) := by
  have hd := fderivWithin_pullback_time oneNodeSecondNeckDomain hq
    (oneNodeSecondNodalChart.smooth q hq) (uniqueDiffOn_endHalfStrip _)
    (oneNodeTriangle_surface_subset_secondNeck (oneNodeSecondNodalChart.mapsTo_surface hq))
    (fun _ hp ↦ oneNodeSecondNodalChart_time hp) v
  rw [oneNodeSecondNeckForm, oneNodeSecondNodalChart_time hq]
  exact congrArg (· * H (q.2, x)) hd

end JainFirst.NativeInterface.V2
