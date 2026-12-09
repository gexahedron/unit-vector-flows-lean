module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

/-! A nonzero signed affine scale is the actual dilation of the
Riemann sphere. Join it to the identity in the complex units and use
the already proved joint Möbius action on the entire sphere. This
fixes the marked infinity throughout; no degree or sign is guessed. -/

@[expose] public noncomputable section

open Complex Matrix Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) ℂ

private def nativeSphereScaleGL (u : ℂˣ) : GL₂ where
  val := !![(u:ℂ),0;0,1]
  inv := !![((u⁻¹:ℂˣ):ℂ),0;0,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem nativeSphereScaleGL_one : nativeSphereScaleGL 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nativeSphereScaleGL]

private theorem nativeSphereScaleGL_continuous : Continuous nativeSphereScaleGL := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_,continuous_matrix fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals first | exact Units.continuous_val | exact continuous_const
  · fin_cases i <;> fin_cases j
    all_goals first | exact Units.continuous_coe_inv | exact continuous_const

private theorem nativeSphereScaleGL_coe (u : ℂˣ) (z : ℂ) :
    nativeSphereScaleGL u • (z:OnePoint ℂ) = (((u:ℂ)*z:ℂ):OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [nativeSphereScaleGL]

private theorem nativeSphereScaleGL_infty (u : ℂˣ) :
    nativeSphereScaleGL u • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  OnePoint.smul_infty_eq_self_iff.mpr (by simp [nativeSphereScaleGL])

/-- The genuine affine rescaling extends at the marked infinity and is
homotopic to the unchanged sphere map, preserving the marked value
pointwise throughout the homotopy. -/
theorem exists_native_sphere_signed_scale_homotopy
    {M : Type*} [TopologicalSpace M] (cap : C(OnePoint ℂ,M)) (α : ℂ) (hα : α ≠ 0) :
    ∃ w : C(OnePoint ℂ,M), (∃ H : cap.Homotopy w, ∀ t : unitInterval,
      H (t,OnePoint.infty) = cap OnePoint.infty) ∧
      w OnePoint.infty = cap OnePoint.infty ∧ ∀ z : ℂ, w z = cap (α*z) := by
  let u : ℂˣ := Units.mk0 α hα
  let P : Path (1:ℂˣ) u := (PathConnectedSpace.joined 1 u).somePath
  let w : C(OnePoint ℂ,M) := cap.comp
    ⟨fun z ↦ nativeSphereScaleGL u • z, continuous_const_smul (nativeSphereScaleGL u)⟩
  let H : cap.Homotopy w :=
    { toFun := fun q ↦ cap (nativeSphereScaleGL (P q.1) • q.2)
      continuous_toFun := cap.continuous.comp
        ((nativeSphereScaleGL_continuous.comp (P.continuous.comp continuous_fst)).smul continuous_snd)
      map_zero_left := by
        intro z
        rw [P.source,nativeSphereScaleGL_one,one_smul]
      map_one_left := by
        intro z
        change cap (nativeSphereScaleGL (P 1) • z) = cap (nativeSphereScaleGL u • z)
        rw [P.target] }
  refine ⟨w,⟨H,?_⟩,?_,?_⟩
  · intro t
    exact congrArg cap (nativeSphereScaleGL_infty (P t))
  · exact congrArg cap (nativeSphereScaleGL_infty u)
  · intro z
    exact congrArg cap (nativeSphereScaleGL_coe u z)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_native_sphere_signed_scale_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_native_sphere_signed_scale_homotopy
