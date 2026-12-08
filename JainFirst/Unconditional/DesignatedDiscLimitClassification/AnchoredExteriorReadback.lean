module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.FullWitnessRoot
public import JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.UnaryStripPolygonSolution

/-! Read back the original outgoing chord from the *same* convergent native
representative once its exterior assignment is anchored at the root. This
does not assert that the current convergence definition enforces anchoring. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscLimits

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : FloerGeometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- The repaired outgoing-exterior clause, on the given representative, is
exactly the root hypothesis used in the existing unary face classification. -/
theorem unary_rootEnds_zero_of_anchored_exterior
    {a b : O} {input output : D.Generators a b}
    {v : ParametrizedBuilding D J} {lim : FullBuilding D J}
    (hLim : Quotient.mk (buildingSetoid D J) v = lim)
    (external : Fin 2 → Fin (v.val.edges + 1) × ℕ)
    (hRoot : external 0 = (0,0))
    (hEnds : ∀ i, ((v.val.component (external i).1).ends D J)[(external i).2]? =
      some (D.endPaths (![a,b]) (unaryInputs D a b input) output i)) :
    (FullBuilding.rootEnds D J lim)[0]? = some output.val := by
  rw [← hLim, rootEnds_mk]
  have h := hEnds 0
  rw [hRoot, unary_endPaths_eq] at h
  exact h

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_rootEnds_zero_of_anchored_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_rootEnds_zero_of_anchored_exterior
