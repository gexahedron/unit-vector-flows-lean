module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-! Two actual barycentric coordinates for the positive centered real
rectangle. These are the literal vertices of its two signed triangles. -/

@[expose] public noncomputable section

open Convexity
open scoped BigOperators

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

/-- The convex-space instance here is exactly the module one used in
the native signed strip's `affineSimplex`, not the unrelated
definitional product instance. -/
def moduleAffineTrianglePoint (v : Fin 3 → ℝ × ℝ) (z : StdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  @StdSimplex.affineMapMk ℝ inferInstance inferInstance inferInstance (Fin 3) (ℝ × ℝ)
    (ConvexSpace.ofModule (R := ℝ) (M := ℝ × ℝ)) v z

private theorem moduleAffineTrianglePoint_eq_sum (v : Fin 3 → ℝ × ℝ)
    (z : StdSimplex ℝ (Fin 3)) : moduleAffineTrianglePoint v z = ∑ i, z.weights i • v i := by
  let _ : ConvexSpace ℝ (ℝ × ℝ) := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ (ℝ × ℝ) := IsModuleConvexSpace.of_module
  exact StdSimplex.affineMapMk_apply_eq_sum_of_fintype v z

private theorem centered_scalar_lower (x r a b c : ℝ) (h : a+b+c = 1) :
    a*(x-r)+b*(x+r)+c*(x+r) = x+r*(2*(1-a)-1) := by
  have hb : b = 1-a-c := by linarith
  rw [hb]
  ring

private theorem centered_scalar_upper (x r a b c : ℝ) (h : a+b+c = 1) :
    a*(x-r)+b*(x-r)+c*(x+r) = x+r*(2*c-1) := by
  have hb : b = 1-a-c := by linarith
  rw [hb]
  ring


theorem centeredLowerTriangle_affine_point (x y r : ℝ)
    (z : StdSimplex ℝ (Fin 3)) :
    moduleAffineTrianglePoint ![(x-r,y-r),(x+r,y-r),(x+r,y+r)] z =
      (x+r*(2*(1-z.weights 0)-1),y+r*(2*z.weights 2-1)) := by
  rw [moduleAffineTrianglePoint_eq_sum]
  change (∑ i : Fin 3, z.weights i • ![(x-r,y-r),(x+r,y-r),(x+r,y+r)] i) = _
  rw [Fin.sum_univ_three]
  apply Prod.ext
  · change z.weights 0*(x-r)+z.weights 1*(x+r)+z.weights 2*(x+r) = x+r*(2*(1-z.weights 0)-1)
    exact centered_scalar_lower x r _ _ _ z.total_fin_three
  · change z.weights 0*(y-r)+z.weights 1*(y-r)+z.weights 2*(y+r) = y+r*(2*z.weights 2-1)
    exact centered_scalar_upper y r _ _ _ z.total_fin_three

theorem centeredUpperTriangle_affine_point (x y r : ℝ)
    (z : StdSimplex ℝ (Fin 3)) :
    moduleAffineTrianglePoint ![(x-r,y-r),(x-r,y+r),(x+r,y+r)] z =
      (x+r*(2*z.weights 2-1),y+r*(2*(1-z.weights 0)-1)) := by
  rw [moduleAffineTrianglePoint_eq_sum]
  change (∑ i : Fin 3, z.weights i • ![(x-r,y-r),(x-r,y+r),(x+r,y+r)] i) = _
  rw [Fin.sum_univ_three]
  apply Prod.ext
  · change z.weights 0*(x-r)+z.weights 1*(x-r)+z.weights 2*(x+r) = x+r*(2*z.weights 2-1)
    exact centered_scalar_upper x r _ _ _ z.total_fin_three
  · change z.weights 0*(y-r)+z.weights 1*(y+r)+z.weights 2*(y+r) = y+r*(2*(1-z.weights 0)-1)
    exact centered_scalar_lower y r _ _ _ z.total_fin_three

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centeredLowerTriangle_affine_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centeredLowerTriangle_affine_point
/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centeredUpperTriangle_affine_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centeredUpperTriangle_affine_point
