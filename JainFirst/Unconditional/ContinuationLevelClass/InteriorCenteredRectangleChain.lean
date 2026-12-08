module

public import JainFirst.Floer.BoundaryScaleTransversePrism
public import JainFirst.SquareThomLift
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCenteredTrianglePoints
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.SquareThomLift
import all JainFirst.StripRelativeClassSquareCore

/-! Literal centered affine reading of the two original signed triangles. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Convexity HomologicalComplex Metric Set TauCeti Topology
open scoped BigOperators Simplicial unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {M : Type} [TopologicalSpace M]

def centeredPhysicalRead (f : C(ℝ × ℝ,M)) (x y r : ℝ) :
    C(unitInterval × unitInterval,M) :=
  f.comp ⟨fun z ↦ (x+r*(2*(z.1:ℝ)-1),y+r*(2*(z.2:ℝ)-1)), by
    apply Continuous.prodMk <;> fun_prop⟩

theorem centeredPhysicalRead_chain (f : C(ℝ × ℝ,M)) (x y r : ℝ) :
    patchRectangleChain f (x-r) (x+r) (y-r) (y+r) =
      squareTwoChain (centeredPhysicalRead f x y r) := by
  let a := x-r
  let b := x+r
  let c := y-r
  let d := y+r
  let G := centeredPhysicalRead f x y r
  have hL : affineSimplex f ![(a,c),(b,c),(b,d)] = G.comp squareLowerTriangle := by
    ext z
    have H : moduleAffineTrianglePoint ![(a,c),(b,c),(b,d)] z =
        (x+r*(2*(1-z.weights 0)-1),y+r*(2*z.weights 2-1)) := centeredLowerTriangle_affine_point x y r z
    change f (moduleAffineTrianglePoint _ z) = f _
    rw [H]
    rfl
  have hU : affineSimplex f ![(a,c),(a,d),(b,d)] = G.comp squareUpperTriangle := by
    ext z
    have H : moduleAffineTrianglePoint ![(a,c),(a,d),(b,d)] z =
        (x+r*(2*z.weights 2-1),y+r*(2*(1-z.weights 0)-1)) := centeredUpperTriangle_affine_point x y r z
    change f (moduleAffineTrianglePoint _ z) = f _
    rw [H]
    rfl
  change patchRectangleChain f a b c d = squareTwoChain G
  unfold patchRectangleChain squareTwoChain affineChain
  exact congrArg₂ (· - ·) (congrArg squareSimplexChain hL) (congrArg squareSimplexChain hU)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centeredPhysicalRead_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centeredPhysicalRead_chain
