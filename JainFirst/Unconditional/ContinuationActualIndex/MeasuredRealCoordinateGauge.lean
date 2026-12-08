module
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-! Fixed coordinate transport of a real fibre gauge. The cylindrical
consumer substitutes the literal native planar shear and compact
clock, keeping the selected measured equivalences at both ends. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 800000

variable {E V X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Read a given original gauge in the fixed measured coordinates. -/
def measuredRealGauge (e : E ≃L[ℝ] V) (S : E ≃L[ℝ] E) : V ≃L[ℝ] V :=
  (e.symm.trans S).trans e

@[simp] theorem measuredRealGauge_apply (e : E ≃L[ℝ] V) (S : E ≃L[ℝ] E) (z : V) :
    measuredRealGauge e S z = e (S (e.symm z)) := rfl

theorem continuous_measuredRealGauge [TopologicalSpace X]
    (e : E ≃L[ℝ] V) (S : X → E ≃L[ℝ] E)
    (hS : Continuous fun x ↦ (S x : E →L[ℝ] E)) :
    Continuous fun x ↦ (measuredRealGauge e (S x) : V →L[ℝ] V) := by
  change Continuous fun x ↦ e.toContinuousLinearMap.comp
    ((S x).toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  exact continuous_const.clm_comp (hS.clm_comp continuous_const)

theorem measuredRealGauge_refl (e : E ≃L[ℝ] V) :
    measuredRealGauge e (ContinuousLinearEquiv.refl ℝ E) = ContinuousLinearEquiv.refl ℝ V := by
  apply ContinuousLinearEquiv.ext
  funext z
  exact e.apply_symm_apply z

/-- Common actual real comparison carries the same gauge on both
measured models exactly, not only for the outer trace points. -/
theorem measuredRealGauge_common_comparison
    (e f : E ≃L[ℝ] V) (U : V ≃L[ℝ] V) (C S : E ≃L[ℝ] E)
    (hU : ∀ x, U (e x) = f (C x))
    (hC : ∀ x, C (S x) = S (C x)) (z : V) :
    U (measuredRealGauge e S z) = measuredRealGauge f S (U z) := by
  obtain ⟨x,rfl⟩ := e.surjective z
  have hArg : f.symm (U (e x)) = C x :=
    (congrArg f.symm (hU x)).trans (f.symm_apply_apply (C x))
  rw [measuredRealGauge_apply, measuredRealGauge_apply,
    e.symm_apply_apply,hArg,hU,hC]

/-- The literal image of the exact old trace is preserved when the same
gauge is read after measured change of coordinates. -/
theorem measuredRealGauge_map_native_plane
    (e : E ≃L[ℝ] V) (S : E ≃L[ℝ] E) (P : Submodule ℝ E) :
    (P.map e.toLinearMap).map (measuredRealGauge e S).toLinearMap =
      (P.map S.toLinearMap).map e.toLinearMap := by
  rw [← Submodule.map_comp e.toLinearMap (measuredRealGauge e S).toLinearMap P,
    ← Submodule.map_comp S.toLinearMap e.toLinearMap P]
  congr 1
  apply LinearMap.ext
  intro y
  change e (S (e.symm (e y))) = e (S y)
  rw [e.symm_apply_apply]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.continuous_measuredRealGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_measuredRealGauge

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.measuredRealGauge_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measuredRealGauge_refl

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.measuredRealGauge_common_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measuredRealGauge_common_comparison

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.measuredRealGauge_map_native_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measuredRealGauge_map_native_plane

end JainFirst.Unconditional.ContinuationActualIndex

