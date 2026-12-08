module

public import JainFirst.EquatorRelativeArea
import all JainFirst.EquatorRelativeArea
import all JainFirst.TrineSphereDegrees
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The positive generator already used for the supported cap excision
and the native absolute sphere generator use the same actual
stereographic compactification and Euclidean orientation. -/

@[expose] public noncomputable section

open CategoryTheory Complex TauCeti Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

theorem native_unit_sphere_class_eq_oriented_riemann_sphere_class
    {M : Type} [TopologicalSpace M] (f : C(OnePoint ℂ,M)) :
    ContinuousMap.singularHomologyMap ℤ 2
      (f.comp (OnePoint.homeomorphSphere.symm : C(UnitSphere,OnePoint ℂ))) orientedSphereClass =
    ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass := by
  let t : C(UnitSphere,OnePoint ℂ) := OnePoint.homeomorphSphere.symm
  have hOri : orientedSphereClass = sphereTwoHomologyIso.inv 1 := by
    simp only [orientedSphereClass,orientedSphereH2]
    rfl
  have hGen : ContinuousMap.singularHomologyMap ℤ 2 t orientedSphereClass =
      equatorRiemannSphereClass := by
    unfold equatorRiemannSphereClass
    exact congrArg (ContinuousMap.singularHomologyMap ℤ 2 t) hOri
  exact (ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 2) f t orientedSphereClass).trans
    (congrArg (ContinuousMap.singularHomologyMap ℤ 2 f) hGen)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_unit_sphere_class_eq_oriented_riemann_sphere_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_unit_sphere_class_eq_oriented_riemann_sphere_class
