module

public import JainFirst.DiscBoundaryExpansionEmbedding
public import JainFirst.Floer.PolygonFilling
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.DiscBoundaryExpansionPartition
import all JainFirst.Floer.PolygonFilling
import Mathlib.Tactic

/-! The explicit expanded-source range in the precise boundary-arc interface. -/

public noncomputable section

open Complex Function Set Topology
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

theorem mem_expandedEndArc_iff {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (y : closedDisc) :
    (y : ℂ) ∈ expandedEndArc d i ↔
      y ∈ range (boundaryInclusion.comp (boundaryArc (beginAngle d i) (endAngle d i))) := by
  let a := beginAngle d i
  let b := endAngle d i
  have hab : a < b := (angleRange d i).2.1
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨θ, hθ, hθy⟩
    have hq : (θ - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hθ.1) hba.le, ?_⟩
      apply (div_le_one hba).mpr
      linarith [hθ.2]
    let q : ChordInterval := ⟨(θ - a) / (b - a), hq⟩
    refine ⟨q, Subtype.ext ?_⟩
    have hparam : a + (b - a) * ((θ - a) / (b - a)) = θ := by
      field_simp [hba.ne']
      ring
    change Complex.exp (((a + (b - a) * (q : ℝ) : ℝ) : ℂ) * I) = (y : ℂ)
    change Complex.exp (((a + (b - a) * ((θ - a) / (b - a)) : ℝ) : ℂ) * I) = (y : ℂ)
    rw [hparam]
    exact hθy
  · rintro ⟨q, hq⟩
    have ht : a + (b - a) * (q : ℝ) ∈ Icc a b := by
      constructor <;> nlinarith [q.property.1, q.property.2]
    refine ⟨a + (b - a) * (q : ℝ), ht, ?_⟩
    exact congrArg Subtype.val hq

theorem range_expandedSourceMap_boundaryArc {n : ℕ} (d : PolygonDomain n) :
    range (expandedSourceMap d) =
      (⋃ i, range (boundaryInclusion.comp (boundaryArc (beginAngle d i) (endAngle d i))))ᶜ := by
  ext y
  rw [range_expandedSourceMap]
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_expandedEndArc_iff]

end JainFirst.DiscBoundaryExpansion
