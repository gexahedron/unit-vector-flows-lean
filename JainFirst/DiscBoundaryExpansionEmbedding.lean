module

public import JainFirst.DiscBoundaryExpansionTopology
public import JainFirst.DiscBoundaryExpansionPartition
public import JainFirst.PuncturedCompactEmbedding
import all JainFirst.DiscBoundaryExpansionPartition
import all JainFirst.Floer.Polygon
import Mathlib.Tactic

/-! The full punctured-disc expansion has exactly the complement of the end arcs as its image. -/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

theorem openDisc_subset_surface {n : ℕ} (d : PolygonDomain n) : openDisc ⊆ d.surface := by
  intro z hz
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine ⟨mem_closedBall_zero_iff.mpr hn.le, ?_⟩
  rintro ⟨i, rfl⟩
  have hp : ‖d.puncture i‖ = 1 := by simp [PolygonDomain.puncture]
  rw [hp] at hn
  exact (lt_irrefl 1) hn

theorem expandedEndArc_subset_boundary {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    expandedEndArc d i ⊆ discBoundary := by
  rintro z ⟨t, _, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  exact Complex.norm_exp_ofReal_mul_I t

/-- All boundary gaps and the whole interior are covered, with exactly the closed end arcs removed. -/
theorem expandPoint_image_surface {n : ℕ} (d : PolygonDomain n) :
    expandPoint d '' d.surface = closedDisc \ ⋃ i, expandedEndArc d i := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    refine ⟨mem_closedBall_zero_iff.mpr (by simpa only [norm_expandPoint] using hn), ?_⟩
    rcases lt_or_eq_of_le hn with hlt | heq
    · rintro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have hb := mem_sphere_zero_iff_norm.mp (expandedEndArc_subset_boundary d i hi)
      rw [norm_expandPoint] at hb
      linarith
    · have hb : expandPoint d z ∈ expandPoint d '' (d.surface ∩ discBoundary) :=
        ⟨z, ⟨hz, mem_sphere_zero_iff_norm.mpr heq⟩, rfl⟩
      rw [expandPoint_image_boundary] at hb
      exact hb.2
  · rintro ⟨hy, havoid⟩
    have hn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    rcases lt_or_eq_of_le hn with hlt | heq
    · obtain ⟨z, hz, he⟩ := (expandPoint_bijOn_openDisc d).surjOn
        (mem_ball_zero_iff.mpr hlt)
      exact ⟨z, openDisc_subset_surface d hz, he⟩
    · have hb : y ∈ discBoundary \ ⋃ i, expandedEndArc d i :=
        ⟨mem_sphere_zero_iff_norm.mpr heq, havoid⟩
      rw [← expandPoint_image_boundary] at hb
      obtain ⟨z, hz, he⟩ := hb
      exact ⟨z, hz.1, he⟩

/-- The explicit expansion is injective on the entire punctured closed disc. -/
theorem expandPoint_injOn_surface {n : ℕ} (d : PolygonDomain n) :
    InjOn (expandPoint d) d.surface := by
  intro z hz w hw he
  have hn : ‖z‖ = ‖w‖ := by simpa only [norm_expandPoint] using congrArg norm he
  have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (expandPoint_bijOn_openDisc d).injOn (mem_ball_zero_iff.mpr hlt)
      (mem_ball_zero_iff.mpr (hn ▸ hlt)) he
  · exact expandPoint_injOn_boundary d ⟨hz, mem_sphere_zero_iff_norm.mpr heq⟩
      ⟨hw, mem_sphere_zero_iff_norm.mpr (hn ▸ heq)⟩ he

/-- The actual expansion, with source and target restricted to the geometric discs. -/
def expandedSourceMap {n : ℕ} (d : PolygonDomain n) : C(d.surface, closedDisc) where
  toFun z := ⟨expandPoint d z, mem_closedBall_zero_iff.mpr (by
    rw [norm_expandPoint]
    exact mem_closedBall_zero_iff.mp z.property.1)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun z : d.surface ↦ (z : ℂ)) (x := z)
      (continuousAt_expandPoint d z.property) continuousAt_subtype_val

@[simp] theorem expandedSourceMap_coe {n : ℕ} (d : PolygonDomain n) (z : d.surface) :
    (expandedSourceMap d z : ℂ) = expandPoint d z := by
  unfold expandedSourceMap
  rfl

/-- The removed points cannot be limits of the inverse image of any image point. -/
theorem isEmbedding_expandPoint_surface {n : ℕ} (d : PolygonDomain n) :
    IsEmbedding (fun z : d.surface ↦ expandPoint d z) := by
  apply JainFirst.isEmbedding_of_isCompact_of_no_boundary_seq
    (S := d.surface) (C := closedDisc) (f := fun z : d.surface ↦ expandPoint d z)
    (isCompact_closedBall (0 : ℂ) 1) (fun z hz ↦ hz.1)
  · exact continuous_subtype_val.comp (expandedSourceMap d).continuous
  · intro z w he
    exact Subtype.ext (expandPoint_injOn_surface d z.property w.property he)
  · intro x hx a u hux hfu
    have hp : x ∈ range d.puncture := by
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    obtain ⟨i, hi⟩ := hp
    have hux' : Tendsto (fun k ↦ (u k : ℂ)) atTop (𝓝 (d.puncture i)) := by
      rw [hi]
      exact hux
    have hcluster := expandPoint_puncture_cluster d i (fun k ↦ (u k).property) hux' hfu
    have havoid : expandPoint d a ∈ closedDisc \ ⋃ j, expandedEndArc d j := by
      rw [← expandPoint_image_surface]
      exact ⟨a, a.property, rfl⟩
    exact havoid.2 (mem_iUnion.mpr ⟨i, hcluster⟩)

theorem isEmbedding_expandedSourceMap {n : ℕ} (d : PolygonDomain n) :
    IsEmbedding (expandedSourceMap d) := by
  apply (IsEmbedding.subtypeVal.of_comp_iff).mp
  change IsEmbedding (fun z : d.surface ↦ expandPoint d z)
  exact isEmbedding_expandPoint_surface d

theorem range_expandedSourceMap {n : ℕ} (d : PolygonDomain n) :
    range (expandedSourceMap d) = {z : closedDisc | (z : ℂ) ∉ ⋃ i, expandedEndArc d i} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    change expandPoint d z ∉ ⋃ i, expandedEndArc d i
    have h : expandPoint d z ∈ expandPoint d '' d.surface := ⟨z, z.property, rfl⟩
    rw [expandPoint_image_surface] at h
    exact h.2
  · intro hy
    have h : (y : ℂ) ∈ closedDisc \ ⋃ i, expandedEndArc d i := ⟨y.property, hy⟩
    rw [← expandPoint_image_surface] at h
    obtain ⟨z, hz, he⟩ := h
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩

end JainFirst.DiscBoundaryExpansion
