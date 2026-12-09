module

public import JainFirst.TrineAmbientForm
public import JainFirst.Floer.SphereProduct
public import JainFirst.Pairwise.NativeCoefficientAssembly
public import JainFirst.Floer.CliffordTorus
public import Mathlib.Geometry.Manifold.Diffeomorph
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Tactic.FinCases

/-! The concrete smooth coordinate identification of the two three-sphere
presentations used by the local and graph strip constructions. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.TrineReindex

open Floer NativeTrineWeights

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)

set_option backward.isDefEq.respectTransparency false

/-- Read the indexed triple as the actual right-associated sphere product. -/
def toTuple (x : Fin 3 → UnitSphere) : TrineProduct := (x 0,(x 1,x 2))

/-- Read the actual product triple in the vertex numbering. -/
def toPi (p : TrineProduct) : Fin 3 → UnitSphere := ![p.1,p.2.1,p.2.2]

@[simp] theorem toTuple_toPi (p : TrineProduct) : toTuple (toPi p) = p := rfl

@[simp] theorem toPi_toTuple (x : Fin 3 → UnitSphere) : toPi (toTuple x) = x := by
  funext i
  fin_cases i <;> rfl

theorem contMDiff_toTuple : ContMDiff Iπ I₃ ∞ toTuple :=
  contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)

theorem contMDiff_toPi : ContMDiff I₃ Iπ ∞ toPi := by
  apply contMDiff_pi_iff.mpr
  intro i
  fin_cases i
  · exact contMDiff_fst
  · exact contMDiff_fst.comp contMDiff_snd
  · exact contMDiff_snd.comp contMDiff_snd

/-- This coordinate regrouping is a native smooth equivalence. -/
def coordinateDiffeomorph : (Fin 3 → UnitSphere) ≃ₘ⟮Iπ,I₃⟯ TrineProduct where
  toFun := toTuple
  invFun := toPi
  left_inv := toPi_toTuple
  right_inv := toTuple_toPi
  contMDiff_toFun := contMDiff_toTuple
  contMDiff_invFun := contMDiff_toPi

@[simp] theorem coordinateDiffeomorph_apply (x : Fin 3 → UnitSphere) :
    coordinateDiffeomorph x = toTuple x := rfl

@[simp] theorem coordinateDiffeomorph_symm_apply (p : TrineProduct) :
    coordinateDiffeomorph.symm p = toPi p := rfl

/-- The derivative merely regroups the three native sphere tangent vectors. -/
theorem toTuple_derivative (x : Fin 3 → UnitSphere) (v : TangentSpace Iπ x) :
    mfderiv Iπ I₃ toTuple x v = (v 0,(v 1,v 2)) := by
  unfold toTuple
  rw [mfderiv_prodMk (hasMFDerivAt_apply (0 : Fin 3) x).mdifferentiableAt
    ((hasMFDerivAt_apply (1 : Fin 3) x).mdifferentiableAt.prodMk
      (hasMFDerivAt_apply (2 : Fin 3) x).mdifferentiableAt),
    mfderiv_prodMk (hasMFDerivAt_apply (1 : Fin 3) x).mdifferentiableAt
      (hasMFDerivAt_apply (2 : Fin 3) x).mdifferentiableAt]
  simp only [TauCeti.mfderiv_apply]
  rfl

/-- The inverse derivative lists the same three tangent vectors in order. -/
theorem toPi_derivative (p : TrineProduct) (v : TangentSpace I₃ p) :
    mfderiv I₃ Iπ toPi p v = ![v.1,v.2.1,v.2.2] := by
  have hd (i : Fin 3) : MDifferentiableAt I₃ (𝓡 2) (fun p ↦ toPi p i) p := by
    fin_cases i
    · exact mdifferentiableAt_fst
    · exact mdifferentiableAt_fst.comp p mdifferentiableAt_snd
    · exact mdifferentiableAt_snd.comp p mdifferentiableAt_snd
  rw [TauCeti.mfderiv_pi hd]
  funext i
  fin_cases i
  · change mfderiv I₃ (𝓡 2) Prod.fst p v = v.1
    rw [mfderiv_fst]; rfl
  · change mfderiv I₃ (𝓡 2) (Prod.fst ∘ Prod.snd) p v = v.2.1
    rw [mfderiv_comp_apply p mdifferentiableAt_fst mdifferentiableAt_snd,
      mfderiv_fst,mfderiv_snd]
    rfl
  · change mfderiv I₃ (𝓡 2) (Prod.snd ∘ Prod.snd) p v = v.2.2
    rw [mfderiv_comp_apply p mdifferentiableAt_snd mdifferentiableAt_snd,
      mfderiv_snd,mfderiv_snd]
    rfl

/-- The coordinate reads coincide with the native relative-degree projections. -/
theorem toPi_coordinate (p : TrineProduct) (i : Fin 3) :
    toPi p i = trineSphereProjection i p := by
  fin_cases i <;> rfl

/-- The two indexed boundary conditions used by VertexProduct. -/
def piLabels (b : Bool) : Set (Fin 3 → UnitSphere) :=
  Bool.rec trine (cliffordTorus (Fin 3)) b

/-- The coordinate equivalence identifies the literal two boundary subsets. -/
theorem toTuple_mem_nativeLabels (b : Bool) (x : Fin 3 → UnitSphere) :
    toTuple x ∈ NativeTorusWeights.nativeLabels b ↔ x ∈ piLabels b := by
  cases b
  · change trineMomentCoordinates (toTuple x) = 0 ↔ x ∈ trine
    rw [trineMomentCoordinates_eq_zero_iff_mem_trine]
    change toPi (toTuple x) ∈ trine ↔ x ∈ trine
    rw [toPi_toTuple]
  · change (∀ i : Fin 3, (trineSphereProjection i (toTuple x) : Vec3) 2 = 0) ↔
      ∀ i : Fin 3, (x i : Vec3) 2 = 0
    simp only [← toPi_coordinate,toPi_toTuple]

/-- The inverse equivalence has the same literal boundary identification. -/
theorem toPi_mem_piLabels (b : Bool) (p : TrineProduct) :
    toPi p ∈ piLabels b ↔ p ∈ NativeTorusWeights.nativeLabels b := by
  rw [← toTuple_mem_nativeLabels,toTuple_toPi]

/-- The coordinate regrouping preserves the literal equal-area forms. -/
theorem toTuple_area (x : Fin 3 → UnitSphere) (v w : TangentSpace Iπ x) :
    trineProductForm.eval₂ (toTuple x) (mfderiv Iπ I₃ toTuple x v)
      (mfderiv Iπ I₃ toTuple x w) = (sphereProductForm (Fin 3)).eval₂ x v w := by
  rw [toTuple_derivative, toTuple_derivative, sphereProductForm_eval]
  unfold trineProductForm
  rw [SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
  simp only [toTuple, Fin.sum_univ_three]
  change (sphereAreaForm.eval₂ (x 0) (v 0) (w 0) : ℝ) +
    ((sphereAreaForm.eval₂ (x 1) (v 1) (w 1) : ℝ) +
      (sphereAreaForm.eval₂ (x 2) (v 2) (w 2) : ℝ)) = _
  rw [add_assoc]

/-- Equality of the actual smooth two-forms, with no form-transport assumption. -/
theorem toTuple_mpullback :
    SmoothForm.mpullback toTuple contMDiff_toTuple trineProductForm =
      sphereProductForm (Fin 3) := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_mpullback]
  exact toTuple_area x v w

end JainFirst.Pairwise.TrineReindex
