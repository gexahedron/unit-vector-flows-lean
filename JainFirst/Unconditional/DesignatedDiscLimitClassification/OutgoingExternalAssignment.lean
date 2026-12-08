module

public import JainFirst.Unconditional.DiscLimits.RootedLimits
import all JainFirst.Floer.GeometricCounts

/-! Read the literal output chord at the root of the same full quotient,
from the outgoing external assignment and the unchanged chord-slot clause.
This does not change the building carrier, choose a representative, or
assert that the old convergence relation imposes the outgoing assignment. -/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscLimits

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem full_outgoing_root_slot_of_external_zero
    {n : ℕ} {X : Fin (n+1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {B : ParametrizedBuilding D J} {limit : FullBuilding D J}
    (hLimit : Quotient.mk (buildingSetoid D J) B = limit)
    {external : Fin (n+1) → Fin (B.val.edges+1) × ℕ}
    (hZero : external 0 = (0,0))
    (hEnds : ∀ i, ((B.val.component (external i).1).ends D J)[(external i).2]? =
      some (D.endPaths X x z i)) :
    (FullBuilding.rootEnds D J limit)[0]? = some z.val := by
  rw [← hLimit,rootEnds_mk]
  have h := hEnds 0
  have hOut : D.endPaths X x z 0 = z.val := rfl
  rw [hZero,hOut] at h
  exact h

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.full_outgoing_root_slot_of_external_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.full_outgoing_root_slot_of_external_zero
