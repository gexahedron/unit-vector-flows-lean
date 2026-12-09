module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceRecap
public import JainFirst.Unconditional.Extraction.EnergyArea.EndStokes
import JainFirst.Floer.PolygonCalculus

/-! Smooth longitudinal cutoffs on the actual source ends. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open NativeInterface.PolygonEndLocalization (signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} (d : PolygonDomain n)

/-- Fill the finitely many deleted source points by zero. -/
@[expose] def extendAtPunctures (f : ℂ → F) (w : ℂ) : F :=
  if w ∈ range d.puncture then 0 else f w

omit [NormedSpace ℝ F] in
theorem extendAtPunctures_eq {f : ℂ → F} {w : ℂ} (hw : w ∈ d.surface) :
    extendAtPunctures d f w = f w := ite_eq_right hw.2

/-- A smooth field which vanishes near each removed point extends smoothly to
the closed disc. Smoothness is taken within the sides, as for the original maps. -/
theorem contDiffOn_extendAtPunctures {f : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f d.surface)
    (hz : ∀ i, f =ᶠ[𝓝[d.surface] (d.puncture i)] fun _ ↦ 0) :
    ContDiffOn ℝ ∞ (extendAtPunctures d f) closedDisc := by
  intro w hw
  by_cases hp : w ∈ range d.puncture
  · obtain ⟨i, rfl⟩ := hp
    have he : extendAtPunctures d f =ᶠ[𝓝[closedDisc] (d.puncture i)] fun _ ↦ 0 := by
      have h := eventually_nhdsWithin_iff.mp (hz i)
      filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with z hzc hzf
      by_cases hzp : z ∈ range d.puncture
      · simp only [extendAtPunctures, ite_eq_left hzp]
      · exact (extendAtPunctures_eq d ⟨hzc, hzp⟩).trans (hzf ⟨hzc, hzp⟩)
    exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem he hw
  · have hnot : (range d.puncture)ᶜ ∈ 𝓝 w := d.isOpen_compl_punctures.mem_nhds hp
    have hsurf : d.surface ∈ 𝓝[closedDisc] w := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnot] with z hzc hzp
      exact ⟨hzc, hzp⟩
    refine ((hf w ⟨hw, hp⟩).mono_of_mem_nhdsWithin hsurf).congr_of_eventuallyEq_of_mem ?_ hw
    filter_upwards [hsurf] with z hz
    exact extendAtPunctures_eq d hz

end Extension

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))

/-- Signed longitudinal depth in the inverse chart, positive towards each puncture. -/
@[expose] def endDepth (i : Fin (n + 1)) (w : ℂ) : ℝ :=
  signedEndLength i ((coord i).toFun w)

theorem contDiffAt_endDepth (i : Fin (n + 1)) {w : ℂ} (hw : w ∈ d.surface) :
    ContDiffAt ℝ ∞ (endDepth D coord i) w :=
  (contDiff_signedEndLength_for_recap i).contDiffAt.comp w ((coord i).smooth w hw)

theorem endDepth_chart (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    endDepth D coord i ((D.endChart i).toFun q) = signedEndLength i q := by
  unfold endDepth
  rw [(coord i).toFun_chart q hq]

/-- Positive depths in different ends cannot occur at the same source point. -/
theorem endDepth_other_nonpos {i j : Fin (n + 1)} (hji : j ≠ i)
    {w : ℂ} (hw : w ∈ d.surface) (hi : 0 < endDepth D coord i w) :
    endDepth D coord j w ≤ 0 := by
  by_contra! hj
  exact (Set.disjoint_left.mp (sourceDeepCollar_disjoint D coord le_rfl hji))
    (show w ∈ sourceDeepCollar D coord 0 j from ⟨hw, hj⟩)
    (show w ∈ sourceDeepCollar D coord 0 i from ⟨hw, hi⟩)

/-- A transition from one on the core to zero beyond depth `R + 1`. -/
@[expose] def endCutoff (R : ℝ) (w : ℂ) : ℝ :=
  1 - ∑ i, Real.smoothTransition (endDepth D coord i w - R)

theorem contDiffOn_endCutoff (R : ℝ) : ContDiffOn ℝ ∞ (endCutoff D coord R) d.surface := by
  apply contDiffOn_const.sub
  apply ContDiffOn.sum
  intro i _ w hw
  exact (Real.smoothTransition.contDiff.contDiffAt.comp w
    ((contDiffAt_endDepth D coord i hw).sub contDiffAt_const)).contDiffWithinAt

theorem endCutoff_single {R : ℝ} (hR : 0 ≤ R) {i : Fin (n + 1)}
    {w : ℂ} (hw : w ∈ d.surface) (hi : 0 < endDepth D coord i w) :
    endCutoff D coord R w = 1 - Real.smoothTransition (endDepth D coord i w - R) := by
  unfold endCutoff
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((endDepth_other_nonpos D coord hji hw hi).trans hR))
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem endCutoff_mem_Icc {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w ∈ d.surface) :
    endCutoff D coord R w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i, 0 < endDepth D coord i w
  · obtain ⟨i, hi⟩ := h
    rw [endCutoff_single D coord hR hw hi]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · have hz (i : Fin (n + 1)) : Real.smoothTransition (endDepth D coord i w - R) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((le_of_not_gt fun hi ↦ h ⟨i, hi⟩).trans hR))
    simp only [endCutoff, hz, Finset.sum_const_zero, sub_zero, right_mem_Icc, zero_le_one]

theorem endCutoff_eq_zero {R : ℝ} (hR : 0 ≤ R) {i : Fin (n + 1)}
    {w : ℂ} (hw : w ∈ d.surface) (hi : R + 1 ≤ endDepth D coord i w) :
    endCutoff D coord R w = 0 := by
  rw [endCutoff_single D coord hR hw (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem endCutoff_eventually_zero {R : ℝ} (hR : 0 ≤ R) (i : Fin (n + 1)) :
    endCutoff D coord R =ᶠ[𝓝[d.surface] (d.puncture i)] fun _ ↦ 0 := by
  filter_upwards [sourceDeepCollar_eventually_at_puncture D coord (R + 1) i] with w hw
  exact endCutoff_eq_zero D coord hR hw.1 hw.2.le

theorem endCutoff_eventually_one (w : ℂ) :
    (fun R : ℝ ↦ endCutoff D coord R w) =ᶠ[atTop] fun _ ↦ 1 := by
  have h : ∀ i : Fin (n + 1), ∀ᶠ R : ℝ in atTop, endDepth D coord i w ≤ R :=
    fun i ↦ eventually_ge_atTop _
  filter_upwards [eventually_all.mpr h] with R hR
  have hz (i : Fin (n + 1)) : Real.smoothTransition (endDepth D coord i w - R) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hR i))
  simp only [endCutoff, hz, Finset.sum_const_zero, sub_zero]

/-- The cutoff one-form, now defined smoothly at the original punctures. -/
@[expose] def cutOffEndForm (R : ℝ) (α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) :=
  extendAtPunctures d (fun w ↦ endCutoff D coord R w • α w)

theorem contDiffOn_cutOffEndForm {R : ℝ} (hR : 0 ≤ R)
    {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiffOn ℝ ∞ α d.surface) :
    ContDiffOn ℝ ∞ (cutOffEndForm D coord R α) closedDisc := by
  apply contDiffOn_extendAtPunctures d ((contDiffOn_endCutoff D coord R).smul hα)
  intro i
  filter_upwards [endCutoff_eventually_zero D coord hR i] with w hw
  change endCutoff D coord R w • α w = 0
  rw [hw, zero_smul]

end JainFirst.Unconditional.Extraction.EnergyArea
