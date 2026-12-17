module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous local selection of a scalar shift

A positive shift derivative gives local uniqueness. Continuity of the
phase places the solutions in a fixed compact interval, whose closed
graph yields continuity of the selected shift.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Analysis

set_option maxHeartbeats 1900000

/-- A jointly continuous phase with jointly continuous shift derivative
and a simple zero selects a unique continuous nearby zero. The parameter
space may carry only the compact-open topology. -/
theorem exists_continuous_unique_small_shift {Y : Type} [TopologicalSpace Y]
    (F : ℝ → Y → ℝ) (hF : Continuous (uncurry F))
    (hD : Continuous (fun p : ℝ × Y ↦ deriv (fun r ↦ F r p.2) p.1))
    {y₀ : Y} (hF₀ : F 0 y₀ = 0) (hD₀ : 0 < deriv (fun r ↦ F r y₀) 0) :
    ∃ ε > (0 : ℝ), ∃ U : Set Y, IsOpen U ∧ y₀ ∈ U ∧ ∃ shift : Y → ℝ,
      ContinuousOn shift U ∧ shift y₀ = 0 ∧
      ∀ y ∈ U, shift y ∈ Ioo (-ε) ε ∧ F (shift y) y = 0 ∧
        ∀ r ∈ Icc (-ε) ε, F r y = 0 → r = shift y := by
  classical
  let Pos := {p : ℝ × Y | 0 < deriv (fun r ↦ F r p.2) p.1}
  have hPos : IsOpen Pos := isOpen_lt continuous_const hD
  obtain ⟨R, hR, W, hW, hRW⟩ := mem_nhds_prod_iff.1 (hPos.mem_nhds hD₀)
  obtain ⟨ρ, hρ, hbR⟩ := Metric.mem_nhds_iff.1 hR
  obtain ⟨W₀, hW₀W, hOW₀, hyW₀⟩ := mem_nhds_iff.1 hW
  let ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  have hεle : -ε ≤ ε := (neg_nonpos.mpr hε.le).trans hε.le
  have hzero : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.mpr hε.le, hε.le⟩
  have hIcc : Icc (-ε) ε ⊆ R := by
    intro a ha
    apply hbR
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ha).trans_lt (half_lt_self hρ)
  have hf (y : Y) : Continuous (fun a ↦ F a y) := hF.comp (continuous_id.prodMk continuous_const)
  have hmon (y : Y) (hy : y ∈ W) : StrictMonoOn (fun a ↦ F a y) (Icc (-ε) ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf y).continuousOn
    intro a ha
    have hmem : (a, y) ∈ R ×ˢ W := ⟨hIcc (interior_subset ha), hy⟩
    have hp : (a, y) ∈ Pos := hRW hmem
    exact hp
  have hL : F (-ε) y₀ < 0 := by
    rw [← hF₀]
    exact hmon y₀ (hW₀W hyW₀) (left_mem_Icc.2 hεle) hzero (neg_neg_of_pos hε)
  have hR₀ : 0 < F ε y₀ := by
    rw [← hF₀]
    exact hmon y₀ (hW₀W hyW₀) hzero (right_mem_Icc.2 hεle) hε
  let U := W₀ ∩ {y | F (-ε) y < 0} ∩ {y | 0 < F ε y}
  have hFL : Continuous (fun y ↦ F (-ε) y) := hF.comp (continuous_const.prodMk continuous_id)
  have hFR : Continuous (fun y ↦ F ε y) := hF.comp (continuous_const.prodMk continuous_id)
  have hU : IsOpen U := (hOW₀.inter (isOpen_lt hFL continuous_const)).inter (isOpen_lt continuous_const hFR)
  have hyU : y₀ ∈ U := ⟨⟨hyW₀, hL⟩, hR₀⟩
  let I := Icc (-ε) ε
  have hRoot (y : U) : ∃! a : I, F a.1 y.1 = 0 := by
    obtain ⟨r, hr, hv⟩ := intermediate_value_Icc hεle (hf y.1).continuousOn
      (show (0 : ℝ) ∈ Icc (F (-ε) y.1) (F ε y.1) from ⟨y.2.1.2.le, y.2.2.le⟩)
    refine ⟨⟨r, hr⟩, hv, fun a ha ↦ Subtype.ext ?_⟩
    exact (hmon y.1 (hW₀W y.2.1.1)).injOn a.2 hr (ha.trans hv.symm)
  let f : U → I := fun y ↦ Classical.choose (hRoot y)
  have hfe (y : U) : F (f y).1 y.1 = 0 := (Classical.choose_spec (hRoot y)).1
  have hfu (y : U) (a : I) (ha : F a.1 y.1 = 0) : a = f y := (Classical.choose_spec (hRoot y)).2 a ha
  have hGraph : IsClosed f.graph := by
    have he : f.graph = {p : U × I | F p.2.1 p.1.1 = 0} := by
      ext p
      change f p.1 = p.2 ↔ F p.2.1 p.1.1 = 0
      refine ⟨fun h ↦ ?_, fun h ↦ (hfu p.1 p.2 h).symm⟩
      rw [← h]
      exact hfe p.1
    rw [he]
    exact isClosed_eq (hF.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) continuous_const
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have hfC : Continuous f := continuous_of_isClosed_graph hGraph
  let shift (y : Y) : ℝ := if hy : y ∈ U then (f ⟨y, hy⟩).1 else 0
  have hShift (y : Y) (hy : y ∈ U) : shift y = (f ⟨y, hy⟩).1 := dite_eq_left hy
  refine ⟨ε, hε, U, hU, hyU, shift, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.2
    have heq : U.domRestrict shift = Subtype.val ∘ f := funext fun y ↦ hShift y.1 y.2
    rw [heq]
    exact continuous_subtype_val.comp hfC
  · exact (hShift y₀ hyU).trans (congrArg Subtype.val (hfu ⟨y₀, hyU⟩ ⟨0, hzero⟩ hF₀)).symm
  · intro y hy
    rw [hShift y hy]
    let y' : U := ⟨y, hy⟩
    let a := f y'
    have ha : F a.1 y = 0 := hfe y'
    refine ⟨⟨lt_of_le_of_ne a.2.1 ?_, lt_of_le_of_ne a.2.2 ?_⟩, ha,
      fun r hr he ↦ congrArg Subtype.val (hfu y' ⟨r, hr⟩ he)⟩
    · intro he
      have hle : F (-ε) y = 0 := he ▸ ha
      exact hy.1.2.ne hle
    · intro he
      have hri : F ε y = 0 := he ▸ ha
      exact hy.2.ne' hri

end JainFirst.Analysis

