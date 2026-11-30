module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact

/-! Smooth end and compact-body cutoffs on the original punctured polygon.
The larger insertion cutoffs are identically one on the corresponding
restriction supports. Their products therefore give an exact partition. -/

@[expose] public noncomputable section

open Finset Function Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- Signed longitudinal depth in the actual inverse chart. -/
def endDepth (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  if i = 0 then -(R.chartCoordinate i z).1 else (R.chartCoordinate i z).1

/-- The end restriction cutoff, with a unit transition interval. -/
def endCutoff (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  Real.smoothTransition (R.endDepth i z - cutoff)

/-- The part remaining in the compact body. -/
def bodyCutoff (cutoff : ℝ) (z : ℂ) : ℝ :=
  1 - ∑ i, R.endCutoff cutoff i z

theorem endDepth_contDiffAt (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.endDepth i) z := by
  change ContDiffAt ℝ ∞
    (fun w : ℂ ↦ if i = 0 then -(R.chartCoordinate i w).1 else (R.chartCoordinate i w).1) z
  by_cases hi : i = 0
  · simpa only [ite_eq_left hi] using (R.chartCoordinate_contDiffAt i hz).fst.neg
  · simpa only [ite_eq_right hi] using (R.chartCoordinate_contDiffAt i hz).fst

theorem endCutoff_contDiffAt (cutoff : ℝ) (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.endCutoff cutoff i) z :=
  Real.smoothTransition.contDiffAt.comp z ((R.endDepth_contDiffAt i hz).sub contDiffAt_const)

theorem bodyCutoff_contDiffAt (cutoff : ℝ) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.bodyCutoff cutoff) z :=
  contDiffAt_const.sub (ContDiffAt.sum fun i _ ↦ R.endCutoff_contDiffAt cutoff i hz)

theorem endCutoff_mem_Icc (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) :
    R.endCutoff cutoff i z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem endCutoff_eq_zero_iff (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) :
    R.endCutoff cutoff i z = 0 ↔ R.endDepth i z ≤ cutoff := by
  rw [endCutoff, Real.smoothTransition.zero_iff_nonpos, sub_nonpos]

theorem endCutoff_eq_one {cutoff : ℝ} {i : Fin (n + 1)} {z : ℂ}
    (h : cutoff + 1 ≤ R.endDepth i z) : R.endCutoff cutoff i z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem endDepth_chart (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    R.endDepth i ((R.chart i).toFun p) = if i = 0 then -p.1 else p.1 := by
  simp only [endDepth, R.chartCoordinate_chart i hp]

theorem endCutoff_chart (cutoff : ℝ) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    R.endCutoff cutoff i ((R.chart i).toFun p) =
      Real.smoothTransition ((if i = 0 then -p.1 else p.1) - cutoff) := by
  rw [endCutoff, R.endDepth_chart i hp]

theorem endLengthExceeds_iff_depth (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) :
    endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1 ↔
      cutoff < R.endDepth i z := by
  by_cases hi : i = 0
  · simp only [endLengthExceeds, decide_eq_true hi, ite_true, endDepth, ite_eq_left hi]
    constructor <;> intro h <;> linarith
  · simp [endLengthExceeds, endDepth, hi]

private theorem mem_chartImage_of_endDepth_pos (i : Fin (n + 1)) {z : ℂ}
    (hz : z ∈ d.surface) (h : 0 < R.endDepth i z) :
    z ∈ (R.chart i).toFun '' endHalfStrip (decide (i = 0)) := by
  refine ⟨R.chartCoordinate i z, ⟨?_, R.chartCoordinate_mem_closedStrip i hz⟩,
    R.chart_chartCoordinate i hz⟩
  by_cases hi : i = 0
  · simpa [endHalfStrip, hi] using
      (neg_pos.mp (show 0 < -(R.chartCoordinate i z).1 by simpa only [endDepth, ite_eq_left hi] using h)).le
  · simpa [endHalfStrip, hi] using
      (show 0 < (R.chartCoordinate i z).1 by simpa only [endDepth, ite_eq_right hi] using h).le

/-- Two different original ends cannot both have an active cutoff. -/
theorem endCutoff_eq_zero_of_ne {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    {i j : Fin (n + 1)} (hji : j ≠ i) {z : ℂ} (hz : z ∈ d.surface)
    (hi : R.endCutoff cutoff i z ≠ 0) : R.endCutoff cutoff j z = 0 := by
  by_contra hj
  have hdi := lt_of_not_ge (fun h ↦ hi ((R.endCutoff_eq_zero_iff cutoff i z).2 h))
  have hdj := lt_of_not_ge (fun h ↦ hj ((R.endCutoff_eq_zero_iff cutoff j z).2 h))
  exact (Set.disjoint_left.1 (R.chart_separated hji))
    (R.mem_chartImage_of_endDepth_pos j hz (hcutoff.trans_lt hdj))
    (R.mem_chartImage_of_endDepth_pos i hz (hcutoff.trans_lt hdi))

theorem sum_endCutoff_eq {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) {i : Fin (n + 1)}
    {z : ℂ} (hz : z ∈ d.surface) (hi : R.endCutoff cutoff i z ≠ 0) :
    (∑ j, R.endCutoff cutoff j z) = R.endCutoff cutoff i z := by
  classical
  exact sum_eq_single i (fun j _ hji ↦ R.endCutoff_eq_zero_of_ne hcutoff hji hz hi)
    (fun hm ↦ (hm (mem_univ i)).elim)

theorem bodyCutoff_mem_Icc {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) {z : ℂ}
    (hz : z ∈ d.surface) : R.bodyCutoff cutoff z ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i, R.endCutoff cutoff i z ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [bodyCutoff, R.sum_endCutoff_eq hcutoff hz hi]
    have hB := R.endCutoff_mem_Icc cutoff i z
    constructor <;> linarith [hB.1, hB.2]
  · have hzero : ∀ i, R.endCutoff cutoff i z = 0 := by simpa using h
    simp [bodyCutoff, hzero]

theorem bodyCutoff_eq_zero_of_deep {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    {i : Fin (n + 1)} {z : ℂ} (hz : z ∈ d.surface)
    (hi : cutoff + 1 ≤ R.endDepth i z) : R.bodyCutoff cutoff z = 0 := by
  have hOne := R.endCutoff_eq_one hi
  have hNe : R.endCutoff cutoff i z ≠ 0 := by rw [hOne]; norm_num
  rw [bodyCutoff, R.sum_endCutoff_eq hcutoff hz hNe, hOne, sub_self]

/-- End insertion is one on every active end restriction value. -/
theorem endCutoff_guard_mul (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) :
    R.endCutoff (cutoff - 1) i z * R.endCutoff cutoff i z = R.endCutoff cutoff i z := by
  by_cases hi : R.endCutoff cutoff i z = 0
  · simp only [hi, mul_zero]
  · have hDepth : cutoff < R.endDepth i z :=
      lt_of_not_ge (fun h ↦ hi ((R.endCutoff_eq_zero_iff cutoff i z).2 h))
    rw [R.endCutoff_eq_one (by linarith : cutoff - 1 + 1 ≤ R.endDepth i z), one_mul]

/-- A larger compact-body cutoff is one on every active body restriction value. -/
theorem bodyCutoff_guard_mul {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) {z : ℂ}
    (hz : z ∈ d.surface) :
    R.bodyCutoff (cutoff + 1) z * R.bodyCutoff cutoff z = R.bodyCutoff cutoff z := by
  by_cases hBody : R.bodyCutoff cutoff z = 0
  · simp only [hBody, mul_zero]
  · have hzero (i : Fin (n + 1)) : R.endCutoff (cutoff + 1) i z = 0 := by
      apply (R.endCutoff_eq_zero_iff _ _ _).2
      exact (lt_of_not_ge fun hi ↦ hBody (R.bodyCutoff_eq_zero_of_deep hcutoff hz hi)).le
    have hGuard : R.bodyCutoff (cutoff + 1) z = 1 := by simp [bodyCutoff, hzero]
    rw [hGuard, one_mul]

/-- The literal restriction/insertion products sum to the identity on the surface. -/
theorem guarded_partition {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) {z : ℂ}
    (hz : z ∈ d.surface) :
    R.bodyCutoff (cutoff + 1) z * R.bodyCutoff cutoff z +
      ∑ i, R.endCutoff (cutoff - 1) i z * R.endCutoff cutoff i z = 1 := by
  simp only [R.bodyCutoff_guard_mul hcutoff hz, R.endCutoff_guard_mul]
  exact sub_add_cancel _ _

/-- The body restriction is supported in a compact subset of the original
surface; no punctures are added to the source. -/
theorem exists_compact_bodyCutoff {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧
      ∀ z ∈ d.surface, R.bodyCutoff cutoff z ≠ 0 → z ∈ K := by
  obtain ⟨K, hK, hKd, hMap⟩ := R.exists_compact_clippedSource (cutoff := cutoff + 1) (by linarith)
  refine ⟨K, hK, hKd, fun z hz hBody ↦ ?_⟩
  have hNoDeep (i : Fin (n + 1)) :
      ¬ endLengthExceeds (decide (i = 0)) (cutoff + 1) (R.chartCoordinate i z).1 := by
    have hDepth : R.endDepth i z < cutoff + 1 :=
      lt_of_not_ge fun hi ↦ hBody (R.bodyCutoff_eq_zero_of_deep hcutoff hz hi)
    rw [R.endLengthExceeds_iff_depth]
    exact not_lt_of_ge hDepth.le
  have hEq := R.clippedSource_eq_self_of_no_deep (cutoff + 1) hz hNoDeep
  exact hEq ▸ hMap hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
