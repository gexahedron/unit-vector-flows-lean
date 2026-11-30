module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.Floer.NormalizedPolygonEndCharges
import all JainFirst.Floer.GeometricCounts

/-! The actual counted configurations have signed chord boundaries. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.FloerGeometry

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)
  {n : ℕ} (X : Fin (n + 1) → O)

private theorem sideLabels_rotate (i : Fin (n + 1)) :
    sideLabels X (finRotate (n + 1) i) = X i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finRotate_last]
    rfl
  · have h : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [h]
    rfl

variable (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Every actual configuration has the sum of its input chord charges minus
its output chord charge, including both endpoints in their own brane labels. -/
theorem configurationClass_boundary_endCharges (u : D.Configurations X x z) :
    PolygonClass.boundary (X := TopCat.of M) L (D.configurationClass X x z u) =
      (∑ i, labelledChordEndChain L (X i.castSucc) (X i.succ) (x i).val
        (x i).property.1 (x i).property.2.1) -
      labelledChordEndChain L (X 0) (X (Fin.last n)) z.val z.property.1 z.property.2.1 := by
  have h := u.val.2.normalizedPolygonClassWithLabels_boundary_endCharges
  simp only [sideLabels_rotate] at h
  simpa only [configurationClass, sideLabels, endPaths, Fin.cases_succ, Fin.cases_zero]
    using h

/-- Subtracting the fixed output correction preserves class equality on
each configuration fibre, and hence its classwise source relation. -/
theorem configurationClass_eq_iff_raw (u v : D.Configurations X x z) :
    D.configurationClass X x z u = D.configurationClass X x z v ↔
      u.val.2.polygonClassWithLabels L (sideLabels X) =
        v.val.2.polygonClassWithLabels L (sideLabels X) := by
  change u.val.2.polygonClassWithLabels L (sideLabels X) - outputReversalClass L z.val =
    v.val.2.polygonClassWithLabels L (sideLabels X) - outputReversalClass L z.val ↔ _
  exact sub_left_inj

end JainFirst.Floer.FloerGeometry
