module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PlanarShear
public import JainFirst.Pairwise.NativeLiftedEdgeCollar
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! The physical continuation gauge preserves the full native cylindrical
symplectic form on each fibre, by the exact planar Jacobian and literal
identity on the other factors. -/

@[expose] public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "Isph" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ic" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Isph)
local notation "I" => (ModelWithCorners.prod Ic (sphereProductModel F))

theorem planarGaugeMotion_derivative (r : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I (planarGaugeMotion W r) x v =
      ((fderiv ℝ (cylindricalTestComplexShear W.C W.H r) x.1.1 v.1.1, v.1.2), v.2) := by
  let f := cylindricalTestComplexShear W.C W.H r
  have hfc : ContDiff ℝ ∞ f :=
    (contDiff_cylindricalTestComplexShear W.C W.H).comp (contDiff_const.prodMk contDiff_id)
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x.1.1 :=
    hfc.contMDiff.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun x : M ↦ x.1.1) x :=
    mdifferentiableAt_fst.comp x mdifferentiableAt_fst
  have hq : MDifferentiableAt I Isph (fun x : M ↦ x.1.2) x :=
    mdifferentiableAt_snd.comp x mdifferentiableAt_fst
  change mfderiv I I (fun x : M ↦ ((f x.1.1, x.1.2), x.2)) x v = _
  erw [mfderiv_prodMk ((hf.comp x hp).prodMk hq) mdifferentiableAt_snd,
    mfderiv_prodMk (hf.comp x hp) hq, mfderiv_snd]
  have hq' : mfderiv I Isph (fun x : M ↦ x.1.2) x v = v.1.2 := by
    erw [mfderiv_comp_apply x mdifferentiableAt_snd mdifferentiableAt_fst,
      mfderiv_snd, mfderiv_fst]
    rfl
  have hp' : mfderiv I 𝓘(ℝ, ℂ) (fun x : M ↦ x.1.1) x v = v.1.1 := by
    erw [mfderiv_comp_apply x mdifferentiableAt_fst mdifferentiableAt_fst, mfderiv_fst, mfderiv_fst]
    rfl
  change ((mfderiv I 𝓘(ℝ, ℂ) (f ∘ fun x : M ↦ x.1.1) x v,
    mfderiv I Isph (fun x : M ↦ x.1.2) x v), v.2) = _
  erw [mfderiv_comp_apply x hf hp, hp', hq', mfderiv_eq_fderiv]
  rfl

theorem planarGaugeMotion_preserves_native_form (r : ℝ) (x : M)
    (v w : TangentSpace I x) :
    (nativeLiftedCollarForm.prod (sphereProductForm F)).eval₂ (planarGaugeMotion W r x)
      (mfderiv I I (planarGaugeMotion W r) x v) (mfderiv I I (planarGaugeMotion W r) x w) =
    (nativeLiftedCollarForm.prod (sphereProductForm F)).eval₂ x v w := by
  erw [planarGaugeMotion_derivative, planarGaugeMotion_derivative]
  simp only [planarGaugeMotion, nativeLiftedCollarForm,
    SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    SymplecticForm.constSmooth_apply, stdComplexSymplecticForm_apply]
  dsimp [Manifold.tangentSpaceProdEquiv]
  let a := fderiv ℝ (cylindricalTestComplexShear W.C W.H r) x.1.1 v.1.1
  let b := fderiv ℝ (cylindricalTestComplexShear W.C W.H r) x.1.1 w.1.1
  let c := sphereAreaForm.eval₂ x.1.2.1 v.1.2.1 w.1.2.1 +
    sphereAreaForm.eval₂ x.1.2.2 v.1.2.2 w.1.2.2
  let d := (sphereProductForm F).eval₂ x.2 v.2 w.2
  change a.re * b.im - a.im * b.re + c + d = v.1.1.re * w.1.1.im - v.1.1.im * w.1.1.re + c + d
  exact congrArg (fun n : ℝ ↦ n + c + d)
    (cylindrical_shear_preserves_planar_area W.C W.H r x.1.1 v.1.1 w.1.1)

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.planarGaugeMotion_preserves_native_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.planarGaugeMotion_preserves_native_form
