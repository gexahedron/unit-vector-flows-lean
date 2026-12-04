module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Projections on the complete spliced trace field

A fixed partition joins the two exterior projections to the central
projection. On every overlap the projections have the same range, so
their weighted sum is again a projection onto that range. The compact
central profile is extended by a smooth map which is the identity on the
support of the central weight.
-/

public noncomputable section

open Function Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection

open TauCeti.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A fixed compact longitudinal interval for the central frame. -/
abbrev Window := Icc (-3 : ℝ) 3

instance : CompactSpace Window := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The two exterior weights have disjoint transition intervals. -/
@[expose] def leftWeight (s : ℝ) : ℝ := pregluingCutoff (2*s+3)

@[expose] def rightWeight (s : ℝ) : ℝ := pregluingCutoff (-2*s+3)

@[expose] def middleWeight (s : ℝ) : ℝ := 1-leftWeight s-rightWeight s

theorem contDiff_leftWeight : ContDiff ℝ ∞ leftWeight :=
  contDiff_pregluingCutoff.comp (by fun_prop)

theorem contDiff_rightWeight : ContDiff ℝ ∞ rightWeight :=
  contDiff_pregluingCutoff.comp (by fun_prop)

theorem contDiff_middleWeight : ContDiff ℝ ∞ middleWeight :=
  (contDiff_const.sub contDiff_leftWeight).sub contDiff_rightWeight

theorem leftWeight_eq_zero {s : ℝ} (hs : -1 ≤ s) : leftWeight s = 0 :=
  pregluingCutoff_of_one_le (by linarith)

theorem rightWeight_eq_zero {s : ℝ} (hs : s ≤ 1) : rightWeight s = 0 :=
  pregluingCutoff_of_one_le (by linarith)

theorem middleWeight_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : middleWeight s = 0 := by
  rcases le_abs.mp hs with hs | hs
  · rw [middleWeight, leftWeight_eq_zero (by linarith : -1 ≤ s)]
    have h : rightWeight s = 1 := pregluingCutoff_of_le_neg_one (by linarith)
    rw [h]; ring
  · rw [middleWeight, rightWeight_eq_zero (by linarith : s ≤ 1)]
    have h : leftWeight s = 1 := pregluingCutoff_of_le_neg_one (by linarith)
    rw [h]; ring

/-- This smooth map only samples the compact interval and leaves the
central transition interval fixed. -/
@[expose] def retract (s : ℝ) : ℝ :=
  s * (pregluingCutoff (2*s-5) * pregluingCutoff (-2*s-5))

theorem contDiff_retract : ContDiff ℝ ∞ retract := by
  exact contDiff_id.mul ((contDiff_pregluingCutoff.comp (by fun_prop)).mul
    (contDiff_pregluingCutoff.comp (by fun_prop)))

theorem retract_eq {s : ℝ} (hs : |s| ≤ 2) : retract s = s := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  rw [retract, pregluingCutoff_of_le_neg_one (by linarith : 2*s-5 ≤ -1),
    pregluingCutoff_of_le_neg_one (by linarith : -2*s-5 ≤ -1), mul_one, mul_one]

theorem retract_eq_zero {s : ℝ} (hs : 3 ≤ |s|) : retract s = 0 := by
  rcases le_abs.mp hs with hs | hs
  · rw [retract, pregluingCutoff_of_one_le (by linarith : 1 ≤ 2*s-5), zero_mul, mul_zero]
  · rw [retract, pregluingCutoff_of_one_le (by linarith : 1 ≤ -2*s-5), mul_zero, mul_zero]

theorem retract_mem (s : ℝ) : retract s ∈ Window := by
  by_cases hs : 3 ≤ |s|
  · rw [retract_eq_zero hs]; constructor <;> norm_num
  · have hb : 0 ≤ pregluingCutoff (2*s-5)*pregluingCutoff (-2*s-5) :=
      mul_nonneg (pregluingCutoff_nonneg _) (pregluingCutoff_nonneg _)
    have hb' : pregluingCutoff (2*s-5)*pregluingCutoff (-2*s-5) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pregluingCutoff_le_one _)
        (pregluingCutoff_nonneg _)).trans (by simpa only [one_mul] using pregluingCutoff_le_one (-2*s-5))
    have h : |retract s| ≤ |s| := by
      rw [retract, abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans_eq (mul_one _)
    exact abs_le.mp (h.trans (le_of_not_ge hs))

theorem hasCompactSupport_retract : HasCompactSupport retract := by
  apply HasCompactSupport.intro isCompact_Icc
  intro s hs
  apply retract_eq_zero
  by_contra h
  exact hs (abs_le.mp (le_of_lt (lt_of_not_ge h)))

/-- The compact central readout, as a continuous map of the full line. -/
@[expose] def retractMap : C(ℝ,Window) :=
  ⟨fun s ↦ ⟨retract s,retract_mem s⟩,contDiff_retract.continuous.subtype_mk _⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V

/-- Reading a compact profile through the fixed smooth retraction is
continuous for the supremum norms. -/
@[expose] def extend (c : C(Window,Endo)) : ℝ →ᵇ Endo :=
  (BoundedContinuousFunction.mkOfCompact c).compContinuous retractMap

theorem continuous_extend : Continuous (extend (V := V)) :=
  (BoundedContinuousFunction.continuous_compContinuous retractMap).comp
    (ContinuousMap.isometryEquivBoundedOfCompact Window Endo).continuous

/-- A weighted sum of projections onto a common range is a projection
onto that range; weights that vanish impose no range condition. -/
theorem weighted_projection
    (P : Submodule ℝ V) (w : Fin 3 → ℝ) (p : Fin 3 → Endo)
    (hw : ∑ i, w i = 1)
    (hfix : ∀ i, w i ≠ 0 → ∀ v ∈ P, p i v = v)
    (hmem : ∀ i, w i ≠ 0 → ∀ v, p i v ∈ P) :
    (∀ v, (∑ i, w i • p i) v = v ↔ v ∈ P) ∧
      (∑ i, w i • p i) * (∑ i, w i • p i) = ∑ i, w i • p i := by
  let q : Endo := ∑ i, w i • p i
  have hqmem (v : V) : q v ∈ P := by
    change (∑ i, w i • p i) v ∈ P
    simp only [sum_apply, smul_apply]
    apply P.sum_mem
    intro i _
    by_cases h : w i = 0
    · rw [h,zero_smul]; exact P.zero_mem
    · exact P.smul_mem _ (hmem i h v)
  have hqfix (v : V) (hv : v ∈ P) : q v = v := by
    change (∑ i, w i • p i) v = v
    simp only [sum_apply, smul_apply]
    calc
      _ = ∑ i, w i • v := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : w i = 0
        · rw [h,zero_smul,zero_smul]
        · rw [hfix i h v hv]
      _ = (∑ i, w i) • v := Finset.sum_smul.symm
      _ = v := by rw [hw,one_smul]
  refine ⟨fun v ↦ ⟨fun h ↦ h ▸ hqmem v,hqfix v⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact hqfix (q v) (hqmem v)

end JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
