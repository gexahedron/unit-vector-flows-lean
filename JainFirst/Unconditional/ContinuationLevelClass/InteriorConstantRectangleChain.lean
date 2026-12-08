module

public import JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.StripPrismSubdivisionCore

/-! The exact two signed triangles of the actual constant complement
cancel, not just their external trace. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti Topology
open scoped Simplicial

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem patchRectangleChain_const_eq_zero
    {M : Type} [TopologicalSpace M] (p : M) (a b c d : ℝ) :
    patchRectangleChain (ContinuousMap.const (ℝ × ℝ) p) a b c d = 0 := by
  let P := ContinuousMap.const (ℝ × ℝ) p
  change patchRectangleChain P a b c d = 0
  have hPL : affineSimplex P ![(a,c),(b,c),(b,d)] =
      ContinuousMap.const (StdSimplex ℝ (Fin 3)) p := ContinuousMap.ext fun _ ↦ rfl
  have hPU : affineSimplex P ![(a,c),(a,d),(b,d)] =
      ContinuousMap.const (StdSimplex ℝ (Fin 3)) p := ContinuousMap.ext fun _ ↦ rfl
  unfold patchRectangleChain affineChain
  rw [hPL,hPU,sub_self]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.patchRectangleChain_const_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.patchRectangleChain_const_eq_zero
