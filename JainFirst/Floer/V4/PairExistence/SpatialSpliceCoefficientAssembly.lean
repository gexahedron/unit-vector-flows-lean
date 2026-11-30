module

public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-! The global finite feature formula uses the three actual physical
coefficient readings on genuine plateau overlaps. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Floer.V4

open TauCeti.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- Evaluate the middle finite-feature model on its true compact band.
The clipping is the identity on every point where that model is used. -/
@[expose] def spatialSpliceMiddlePosition (s : ℝ) : ℝ :=
  s*pregluingCutoff (s-3)*pregluingCutoff (-s-3)

theorem contDiff_spatialSpliceMiddlePosition : ContDiff ℝ ∞ spatialSpliceMiddlePosition :=
  (contDiff_id.mul (contDiff_pregluingCutoff.comp (contDiff_id.sub contDiff_const))).mul
    (contDiff_pregluingCutoff.comp (contDiff_id.neg.sub contDiff_const))

theorem spatialSpliceMiddlePosition_eq_of_abs_le_two {s : ℝ} (hs : |s| ≤ 2) :
    spatialSpliceMiddlePosition s = s := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hs
  rw [spatialSpliceMiddlePosition,pregluingCutoff_of_le_neg_one (show s-3 ≤ -1 by linarith),
    pregluingCutoff_of_le_neg_one (show -s-3 ≤ -1 by linarith),mul_one,mul_one]

theorem abs_spatialSpliceMiddlePosition_le_four (s : ℝ) : |spatialSpliceMiddlePosition s| ≤ 4 := by
  by_cases hs : |s| ≤ 4
  · rw [spatialSpliceMiddlePosition,abs_mul,abs_mul]
    have hn (x : ℝ) : |pregluingCutoff x| ≤ 1 := by
      rw [abs_of_nonneg (pregluingCutoff_nonneg x)]
      exact pregluingCutoff_le_one x
    exact ((mul_le_of_le_one_right (by positivity) (hn _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hn _))).trans hs
  · rcases lt_abs.mp (lt_of_not_ge hs) with h | h
    · rw [spatialSpliceMiddlePosition,pregluingCutoff_of_one_le (show 1 ≤ s-3 by linarith),mul_zero,zero_mul,abs_zero]
      norm_num
    · rw [spatialSpliceMiddlePosition,pregluingCutoff_of_one_le (show 1 ≤ -s-3 by linarith),mul_zero,abs_zero]
      norm_num

/-- The exterior coefficient is used only where the actual tube is the
corresponding exterior shifted map. -/
@[expose] def spatialSpliceExteriorWeight (side : Bool) (s : ℝ) : ℝ :=
  pregluingCutoff (2*(if side then -s else s)+3)

theorem contDiff_spatialSpliceExteriorWeight (side : Bool) : ContDiff ℝ ∞ (spatialSpliceExteriorWeight side) := by
  cases side
  · exact contDiff_pregluingCutoff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · exact contDiff_pregluingCutoff.comp ((contDiff_const.mul contDiff_id.neg).add contDiff_const)

theorem spatialSpliceExteriorWeight_left_active {s : ℝ} (hs : spatialSpliceExteriorWeight false s ≠ 0) :
    s < -1 := by
  apply lt_of_not_ge
  intro h
  exact hs (pregluingCutoff_of_one_le (show 1 ≤ 2*s+3 by linarith))

theorem spatialSpliceExteriorWeight_right_active {s : ℝ} (hs : spatialSpliceExteriorWeight true s ≠ 0) :
    1 < s := by
  apply lt_of_not_ge
  intro h
  exact hs (pregluingCutoff_of_one_le (show 1 ≤ 2*(-s)+3 by linarith))

theorem spatialSpliceMiddleWeight_active {s : ℝ}
    (hs : 1-spatialSpliceExteriorWeight false s-spatialSpliceExteriorWeight true s ≠ 0) : |s| < 2 := by
  apply abs_lt.mpr
  refine ⟨lt_of_not_ge (fun h ↦ hs ?_),lt_of_not_ge (fun h ↦ hs ?_)⟩
  · change 1-pregluingCutoff (2*s+3)-pregluingCutoff (2*(-s)+3) = 0
    rw [pregluingCutoff_of_le_neg_one (show 2*s+3 ≤ -1 by linarith),
      pregluingCutoff_of_one_le (show 1 ≤ 2*(-s)+3 by linarith)]
    ring
  · change 1-pregluingCutoff (2*s+3)-pregluingCutoff (2*(-s)+3) = 0
    rw [pregluingCutoff_of_le_neg_one (show 2*(-s)+3 ≤ -1 by linarith),
      pregluingCutoff_of_one_le (show 1 ≤ 2*s+3 by linarith)]
    ring

variable {X Y Z E W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Base" => (X × Y × Z × ℝ × ℝ)

/-- The first two weights select the two translated component models.
The complement selects the middle stationary-chart model. -/
@[expose] def assembleSpatialSpliceCoefficient
    (left : X × E → W) (right : Y × E → W) (middle : Z × E → W) (p : Base × E) : W :=
  p.1.2.2.2.1 • left (p.1.1,p.2) + p.1.2.2.2.2 • right (p.1.2.1,p.2) +
    (1-p.1.2.2.2.1-p.1.2.2.2.2) • middle (p.1.2.2.1,p.2)

/-- All three coordinate expressions are defined on one open product
of their actual finite feature domains. -/
theorem contDiffOn_assembleSpatialSpliceCoefficient
    (left : X × E → W) (right : Y × E → W) (middle : Z × E → W)
    {U : Set X} {V : Set Y} {S : Set Z} {B : Set E}
    (hl : ContDiffOn ℝ ∞ left (U ×ˢ B)) (hr : ContDiffOn ℝ ∞ right (V ×ˢ B))
    (hm : ContDiffOn ℝ ∞ middle (S ×ˢ B)) :
    ContDiffOn ℝ ∞ (assembleSpatialSpliceCoefficient left right middle)
      ((U ×ˢ V ×ˢ S ×ˢ (univ : Set ℝ) ×ˢ (univ : Set ℝ)) ×ˢ B) := by
  let D := (U ×ˢ V ×ˢ S ×ˢ (univ : Set ℝ) ×ˢ (univ : Set ℝ)) ×ˢ B
  have h₀ : ContDiffOn ℝ ∞ (fun p : Base × E ↦ left (p.1.1,p.2)) D :=
    hl.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.1,hp.2⟩)
  have h₁ : ContDiffOn ℝ ∞ (fun p : Base × E ↦ right (p.1.2.1,p.2)) D :=
    hr.comp (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.2.1,hp.2⟩)
  have h₂ : ContDiffOn ℝ ∞ (fun p : Base × E ↦ middle (p.1.2.2.1,p.2)) D :=
    hm.comp (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.2.2.1,hp.2⟩)
  have hw₀ : ContDiff ℝ ∞ (fun p : Base × E ↦ p.1.2.2.2.1) := by fun_prop
  have hw₁ : ContDiff ℝ ∞ (fun p : Base × E ↦ p.1.2.2.2.2) := by fun_prop
  exact ((hw₀.contDiffOn.smul h₀).add (hw₁.contDiffOn.smul h₁)).add
    ((((contDiff_const.sub hw₀).sub hw₁).contDiffOn).smul h₂)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Where each active coordinate is a reading of the same physical
coefficient, the assembled coefficient is that physical coefficient exactly. -/
theorem assembleSpatialSpliceCoefficient_readout
    (left : X × E → W) (right : Y × E → W) (middle : Z × E → W) (p : Base × E)
    (actual : W)
    (h₀ : p.1.2.2.2.1 ≠ 0 → left (p.1.1,p.2) = actual)
    (h₁ : p.1.2.2.2.2 ≠ 0 → right (p.1.2.1,p.2) = actual)
    (h₂ : 1-p.1.2.2.2.1-p.1.2.2.2.2 ≠ 0 → middle (p.1.2.2.1,p.2) = actual) :
    assembleSpatialSpliceCoefficient left right middle p = actual := by
  have h (a : ℝ) (v : W) (hv : a ≠ 0 → v = actual) : a • v = a • actual := by
    by_cases ha : a = 0
    · rw [ha,zero_smul,zero_smul]
    · rw [hv ha]
  rw [assembleSpatialSpliceCoefficient,h _ _ h₀,h _ _ h₁,h _ _ h₂,
    ← add_smul,← add_smul,show p.1.2.2.2.1+p.1.2.2.2.2+(1-p.1.2.2.2.1-p.1.2.2.2.2) = 1 by ring,
    one_smul]

end JainFirst.Floer.V4
