module

public import JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-!
The nodal input on the root and the nodal output on the child are chosen
from the common neck strip. Fixed length shifts put their whole half-strips
inside disjoint collars while retaining the two external charts on each
triangle.
-/

open Complex Function Metric Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private theorem unaryUpperCoordinate_neck (z : ℂ) :
    unaryUpperCoordinate oneNodeNeckDomain z = oneNodeCayleyOffset z := by
  unfold unaryUpperCoordinate normalizedInput
  rw [oneNodeNeck_puncture_zero, div_one, div_one, oneNodeNeck_puncture_one, triangle_puncture_1]
  change inverseCayley z - inverseCayley (cayley (a : ℂ)) =
    inverseCayley z - (a : ℂ)
  rw [inverseCayley_cayley (show 0 ≤ ((a : ℂ)).im by simp)]

private theorem neckEnd_offset (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    oneNodeCayleyOffset ((unaryEndChart oneNodeNeckDomain i).toFun q) =
      stripExp (q.1 + endOffset i) q.2 := by
  rw [← unaryUpperCoordinate_neck, unaryEndChart_apply, canonicalEndChart_apply]
  exact unaryUpperCoordinate_chart _ (show (q.1 + endOffset i, q.2) ∈ closedStrip from hq.2)

private theorem neckInput_offset_le_one {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    ‖oneNodeCayleyOffset ((unaryEndChart oneNodeNeckDomain 1).toFun q)‖ ≤ 1 := by
  rw [neckEnd_offset 1 hq, norm_stripExp, Real.exp_le_one_iff]
  have hq0 : 0 ≤ q.1 := hq.1
  rw [endOffset, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  nlinarith only [Real.pi_pos, hq0, mul_nonneg Real.pi_pos.le hq0]

private theorem neckOutput_one_le_offset {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) :
    1 ≤ ‖oneNodeCayleyOffset ((unaryEndChart oneNodeNeckDomain 0).toFun q)‖ := by
  rw [neckEnd_offset 0 hq, norm_stripExp, Real.one_le_exp_iff]
  have hq0 : q.1 ≤ 0 := hq.1
  rw [endOffset, ite_eq_left (rfl : (0 : Fin 2) = 0)]
  nlinarith only [Real.pi_pos, hq0, mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hq0]

private def nodalScale (i : Fin 2) : ℝ :=
  if i = 0 then max (2 * ‖(a : ℂ) + I‖ / triangleRadius) (2 * separation)
  else min (triangleRadius / 2) (separation / 2)

private theorem nodalScale_pos (i : Fin 2) : 0 < nodalScale i := by
  unfold nodalScale
  split <;> positivity [one_le_norm_a_add_I, triangleRadius_pos, separation_pos]

private def nodalGauge (i : Fin 2) : DiscAutomorphism :=
  oneNodeChildGauge (nodalScale i) (nodalScale_pos i)

private theorem nodalGauge_fixes (i j : Fin 2) :
    (nodalGauge i).toFun (oneNodeNeckDomain.puncture j) = oneNodeNeckDomain.puncture j :=
  oneNodeChildGauge_fixes_neck_marks _ _ j

private def nodalSource (i : Fin 2) : ℝ × ℝ → ℂ :=
  (nodalGauge i).toFun ∘ (unaryEndChart oneNodeNeckDomain i).toFun

private theorem nodalSource_neck (i : Fin 2) :
    MapsTo (nodalSource i) (endHalfStrip (decide (i = 0))) oneNodeNeckDomain.surface :=
  (oneNodeNeckDomain.mapsTo_surface_of_punctures _ (nodalGauge_fixes i)).comp
    (unaryEndChart oneNodeNeckDomain i).mapsTo_surface

private theorem nodalSource_offset (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    ‖oneNodeCayleyOffset (nodalSource i q)‖ =
      nodalScale i * ‖oneNodeCayleyOffset ((unaryEndChart oneNodeNeckDomain i).toFun q)‖ := by
  have hz := (unaryEndChart oneNodeNeckDomain i).mapsTo_surface hq
  unfold nodalSource nodalGauge
  rw [Function.comp_apply, oneNodeChildGauge_offset _ _ hz.1 (neck_surface_ne_one hz),
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (nodalScale_pos i)]

private theorem nodalInput_offset {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    ‖oneNodeCayleyOffset (nodalSource 1 q)‖ ≤ nodalScale 1 := by
  rw [nodalSource_offset 1 hq]
  simpa using mul_le_mul_of_nonneg_left (neckInput_offset_le_one hq) (nodalScale_pos 1).le

private theorem nodalOutput_offset {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) :
    nodalScale 0 ≤ ‖oneNodeCayleyOffset (nodalSource 0 q)‖ := by
  rw [nodalSource_offset 0 hq]
  simpa using mul_le_mul_of_nonneg_left (neckOutput_one_le_offset hq) (nodalScale_pos 0).le

private theorem nodalInput_dist {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    dist (nodalSource 1 q) (normalizedTriangle.puncture 1) ≤ triangleRadius := by
  have hz := nodalSource_neck 1 hq
  have hnorm : ‖oneNodeCayleyOffset (nodalSource 1 q)‖ ≤ triangleRadius / 2 := by
    exact (nodalInput_offset hq).trans (by simp [nodalScale])
  calc
    dist (nodalSource 1 q) (normalizedTriangle.puncture 1) ≤
        ‖(a : ℂ) + I‖ * dist (nodalSource 1 q) (normalizedTriangle.puncture 1) := by
      simpa using mul_le_mul_of_nonneg_right one_le_norm_a_add_I dist_nonneg
    _ = ‖oneNodeCayleyOffset (nodalSource 1 q)‖ * ‖1 - nodalSource 1 q‖ :=
      (offset_norm_mul (neck_surface_ne_one hz)).symm
    _ ≤ (triangleRadius / 2) * 2 :=
      mul_le_mul hnorm (norm_one_sub_le_two hz.1) (norm_nonneg _) (by positivity [triangleRadius_pos])
    _ = triangleRadius := by ring

private theorem nodalOutput_dist {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) :
    dist (nodalSource 0 q) (normalizedTriangle.puncture 0) ≤ triangleRadius := by
  have hz := nodalSource_neck 0 hq
  have hnorm := nodalOutput_offset hq
  rw [triangle_puncture_0, dist_comm, dist_eq_norm]
  apply le_of_mul_le_mul_left (a0 := nodalScale_pos 0)
  calc
    nodalScale 0 * ‖1 - nodalSource 0 q‖ ≤
        ‖oneNodeCayleyOffset (nodalSource 0 q)‖ * ‖1 - nodalSource 0 q‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖(a : ℂ) + I‖ * dist (nodalSource 0 q) (normalizedTriangle.puncture 1) :=
      offset_norm_mul (neck_surface_ne_one hz)
    _ ≤ ‖(a : ℂ) + I‖ * 2 := mul_le_mul_of_nonneg_left (dist_root_node_le_two hz.1) (norm_nonneg _)
    _ = (2 * ‖(a : ℂ) + I‖ / triangleRadius) * triangleRadius := by
      rw [div_mul_cancel₀ _ triangleRadius_pos.ne']
      ring
    _ ≤ nodalScale 0 * triangleRadius := mul_le_mul_of_nonneg_right
      (by simp [nodalScale]) triangleRadius_pos.le

private theorem nodalSource_mapsTo_outerCollar (i : Fin 2) :
    MapsTo (nodalSource i) (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i.castSucc) := by
  intro q hq
  refine ⟨mem_closedBall.mpr ?_, (nodalSource_neck i hq).1⟩
  apply le_trans _ (show triangleRadius ≤ 3 * triangleRadius by linarith [triangleRadius_pos])
  fin_cases i
  · exact nodalOutput_dist hq
  · exact nodalInput_dist hq

private theorem nodalSource_mapsTo_triangle (i : Fin 2) :
    MapsTo (nodalSource i) (endHalfStrip (decide (i = 0))) normalizedTriangle.surface := by
  intro q hq
  have hz := nodalSource_neck i hq
  refine ⟨hz.1, ?_⟩
  rintro ⟨j, hj⟩
  by_cases h : j = i.castSucc
  · exact hz.2 ⟨i, (oneNodeNeckDomain_puncture i).trans (h ▸ hj)⟩
  · have hdist := oneNodeOuterCollar_dist_other_mark (Ne.symm h)
      (nodalSource_mapsTo_outerCollar i hq)
    rw [hj, dist_self] at hdist
    linarith [triangleRadius_pos]

/-- The aligned root input (`i = 1`) or child output (`i = 0`) chart. -/
def oneNodeNodalChart (i : Fin 2) : StripLikeEnd normalizedTriangle i.castSucc :=
  (unaryEndChart oneNodeNeckDomain i).transportMarked (nodalGauge i)
    ((nodalGauge_fixes i i).trans (oneNodeNeckDomain_puncture i)) (by simp)
    (nodalSource_mapsTo_triangle i)

private theorem oneNodeNodalChart_toFun (i : Fin 2) :
    (oneNodeNodalChart i).toFun = nodalSource i := by
  funext q
  unfold oneNodeNodalChart nodalSource
  rw [StripLikeEnd.transportMarked_apply]
  rfl

theorem oneNodeNodalChart_mapsTo_outerCollar (i : Fin 2) :
    MapsTo (oneNodeNodalChart i).toFun (endHalfStrip (decide (i.castSucc = 0)))
      (oneNodeOuterCollar i.castSucc) := by
  rw [oneNodeNodalChart_toFun]
  simpa using nodalSource_mapsTo_outerCollar i

theorem oneNodeNodalChart_root_plateau {q : ℝ × ℝ} (hq : q ∈ endHalfStrip false) :
    ‖oneNodeRootCoordinate ((oneNodeNodalChart 1).toFun q)‖ ≤ oneNodeCayleyGap / 2 := by
  rw [oneNodeNodalChart_toFun, ← oneNodeCayleyOffset_eq_rootCoordinate]
  exact (nodalInput_offset hq).trans (by simp [nodalScale, oneNodeCayleyGap])

theorem oneNodeNodalChart_child_plateau {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) :
    2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate ((oneNodeNodalChart 0).toFun q)‖ := by
  rw [oneNodeNodalChart_toFun, ← oneNodeCayleyOffset_eq_rootCoordinate]
  exact le_trans (by simp [nodalScale, oneNodeCayleyGap]) (nodalOutput_offset hq)

theorem oneNodeNodalChart_time (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i.castSucc = 0))) :
    oneNodeNeckTime ((oneNodeNodalChart i).toFun q) = q.2 := by
  have hq' : q ∈ endHalfStrip (decide (i = 0)) := by simpa using hq
  rw [oneNodeNodalChart_toFun, nodalSource, comp_apply, oneNodeNeckTime,
    unaryTime_automorphism _ _ _ (nodalGauge_fixes i) ((unaryEndChart _ i).mapsTo_surface hq')]
  exact unaryTime_endChart oneNodeNeckDomain i hq'

/-- The common nodal Hamiltonian has the same cylinder expression on both
chosen charts, including their horizontal sides and cutoffs. -/
theorem oneNodeNodalChart_form {M : Type} (H : ℝ × M → ℝ) (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i.castSucc = 0))) (v : ℝ × ℝ) (x : M) :
    oneNodeNeckForm H ((oneNodeNodalChart i).toFun q)
      (fderivWithin ℝ (oneNodeNodalChart i).toFun (endHalfStrip (decide (i.castSucc = 0))) q v)
      x = v.2 * H (q.2, x) := by
  let A := oneNodeNodalChart i
  have hdiff := fderivWithin_pullback_time oneNodeNeckDomain hq (A.smooth q hq)
    (uniqueDiffOn_endHalfStrip _)
    (oneNodeTriangle_surface_subset_neck (A.mapsTo_surface hq))
    (fun _ hp ↦ oneNodeNodalChart_time i hp) v
  rw [oneNodeNeckForm, oneNodeNodalChart_time i hq]
  exact congrArg (· * H (q.2, x)) hdiff

/-- Use the same end choices on both triangles, including when their labels agree. -/
def oneNodeAlignedTriangleChart (i : Fin 3) : StripLikeEnd normalizedTriangle i :=
  if h0 : i = 0 then h0.symm ▸ oneNodeNodalChart 0
  else if h1 : i = 1 then h1.symm ▸ oneNodeNodalChart 1
  else stableEndChart normalizedTriangle i

@[simp] theorem oneNodeAlignedTriangleChart_zero :
    oneNodeAlignedTriangleChart 0 = oneNodeNodalChart 0 := by
  simp [oneNodeAlignedTriangleChart]

@[simp] theorem oneNodeAlignedTriangleChart_one :
    oneNodeAlignedTriangleChart 1 = oneNodeNodalChart 1 := by
  simp [oneNodeAlignedTriangleChart]

@[simp] theorem oneNodeAlignedTriangleChart_two :
    oneNodeAlignedTriangleChart 2 = stableEndChart normalizedTriangle 2 := by
  rw [oneNodeAlignedTriangleChart, dite_eq_right (by decide), dite_eq_right (by decide)]

theorem oneNodeAlignedTriangleChart_mapsTo_outerCollar (i : Fin 3) :
    MapsTo (oneNodeAlignedTriangleChart i).toFun (endHalfStrip (decide (i = 0)))
      (oneNodeOuterCollar i) := by
  fin_cases i
  · change MapsTo (oneNodeAlignedTriangleChart 0).toFun (endHalfStrip _) (oneNodeOuterCollar 0)
    rw [oneNodeAlignedTriangleChart_zero]
    exact oneNodeNodalChart_mapsTo_outerCollar 0
  · change MapsTo (oneNodeAlignedTriangleChart 1).toFun (endHalfStrip _) (oneNodeOuterCollar 1)
    rw [oneNodeAlignedTriangleChart_one]
    exact oneNodeNodalChart_mapsTo_outerCollar 1
  · change MapsTo (oneNodeAlignedTriangleChart 2).toFun (endHalfStrip _) (oneNodeOuterCollar 2)
    rw [oneNodeAlignedTriangleChart_two]
    exact oneNodeStableEnd_mapsTo_outerCollar 2

theorem oneNodeAlignedTriangleChart_separated :
    Pairwise fun i j : Fin 3 ↦
      Disjoint ((oneNodeAlignedTriangleChart i).toFun '' endHalfStrip (decide (i = 0)))
        ((oneNodeAlignedTriangleChart j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (oneNodeOuterCollar_separated hij).mono (oneNodeAlignedTriangleChart_mapsTo_outerCollar i).image_subset
    (oneNodeAlignedTriangleChart_mapsTo_outerCollar j).image_subset

end JainFirst.NativeInterface.V2
