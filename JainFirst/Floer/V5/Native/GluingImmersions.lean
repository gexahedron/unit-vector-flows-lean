module

public import JainFirst.Floer.V5.Geometry
public import JainFirst.TiltedTorusEmbeddings
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import all JainFirst.TrineDiscArea
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Faithful tangent maps for the native gluing boundary parameters

The checked immersion proofs in `TiltedTorusEmbeddings` are private. We reuse their
proofs here for the actual V5 parameter models, and allow any smooth torus placement.
Consequently residual recovery at Morse ports needs no additional immersion hypothesis.
No transversality or choice of perturbation data is assumed.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.NativeGluing

open V4

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private theorem vertexParam_injective_derivative (p : V → TrineLevel) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (sphereProductModel (Dart E)) (vertexBraneParam G φ) p) := by
  intro u w huw
  funext v
  let π : (Dart E → UnitSphere) → TrineProduct :=
    fun q ↦ (q (φ v 0).val, q (φ v 1).val, q (φ v 2).val)
  have hπ : ContMDiff (sphereProductModel (Dart E)) I₃ ∞ π :=
    contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  have hi : ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  have he : π ∘ vertexBraneParam G φ =
      (Subtype.val : TrineLevel → TrineProduct) ∘ (fun q : V → TrineLevel ↦ q v) := by
    funext q
    simp only [comp_apply, π, vertexBraneParam_apply, trineLevelCoordinate]
    rfl
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp))
  rw [he, mfderiv_comp p (hi.mdifferentiableAt (by simp))
    mdifferentiableAt_apply, TauCeti.mfderiv_apply] at hd
  have hh := congrArg (mfderiv (sphereProductModel (Dart E)) I₃ π
    (vertexBraneParam G φ p)) huw
  apply isLagrangianEmbedding_trineLevel.isImmersion.mfderiv_injective (by simp) (p v)
  have hu := DFunLike.congr_fun hd u
  have hw := DFunLike.congr_fun hd w
  exact hu.trans (hh.trans hw.symm)

omit [Fintype V] in
private theorem edgeParam_injective_derivative (p : E → UnitSphere) :
    Injective (mfderiv (sphereProductModel E) (sphereProductModel (Dart E))
      (edgeBraneParam (E := E)) p) := by
  let π : (Dart E → UnitSphere) → E → UnitSphere := fun q e ↦ q (e, false)
  have hπ : ContMDiff (sphereProductModel (Dart E)) (sphereProductModel E) ∞ π :=
    contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply
  exact mfderiv_injective_of_leftInverse (hπ.mdifferentiableAt (by simp))
    (contMDiff_edgeBraneParam.mdifferentiableAt (by simp)) (fun _ ↦ rfl)

private theorem equatorParam_injective_derivative (w : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 2) equatorBraneParam w) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have he : equatorBraneParam = (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘
      (((↑) : ℂ → OnePoint ℂ) ∘ fun z : Circle ↦ (z : ℂ)) := by
    funext z
    exact (roundRiemannSphere_apply ((z : ℂ) : OnePoint ℂ)).symm
  have hfun : (fun z : ℂ ↦ ((1 * z : ℂ) : OnePoint ℂ)) =
      ((↑) : ℂ → OnePoint ℂ) := by simp
  have hcoe := hasMFDerivAt_affineMul 1 (w : ℂ)
  rw [hfun] at hcoe
  have hcid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (w : ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    refine hcoe.mfderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    change v * 1 = v
    exact mul_one v
  have hc : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (w : ℂ)) := by
    rw [hcid]
    exact Function.injective_id
  have hw : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) w) := by
    intro a b hab
    apply injective_mvfderiv_subtypeVal_sphere w
    exact congrArg (NormedSpace.fromTangentSpace (w : ℂ)) hab
  rw [he, mfderiv_comp w (roundRiemannSphere.mdifferentiable (by simp) _)
    (hcoe.mdifferentiableAt.comp w
      ((contMDiff_coe_sphere (n := 1) (m := ∞)).mdifferentiableAt (by simp))),
    mfderiv_comp w hcoe.mdifferentiableAt
      ((contMDiff_coe_sphere (n := 1) (m := ∞)).mdifferentiableAt (by simp))]
  have hr : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundRiemannSphere
      ((w : ℂ) : OnePoint ℂ)) := by
    intro a b hab
    apply (roundRiemannSphere.mfderivToContinuousLinearEquiv
      (by simp) ((w : ℂ) : OnePoint ℂ)).injective
    have h := roundRiemannSphere.mfderivToContinuousLinearEquiv_coe
      (by simp) (x := ((w : ℂ) : OnePoint ℂ))
    exact (DFunLike.congr_fun h a).trans (hab.trans (DFunLike.congr_fun h b).symm)
  exact hr.comp (hc.comp hw)

omit [Fintype V] in
private theorem torusParam_injective_derivative (p : Dart E → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (torusBraneParam (D := Dart E)) p) := by
  intro u w huw
  rw [mfderiv_pi (f := torusBraneParam (D := Dart E)) (fun _ ↦
    (contMDiff_equatorBraneParam.comp contMDiff_apply).mdifferentiableAt (by simp))] at huw
  funext d
  have happ : MDifferentiableAt (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) (𝓡 1)
      (fun x : Dart E → Circle ↦ x d) p :=
    (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 1) d p).mdifferentiableAt
  have hd := mfderiv_comp (f := fun x : Dart E → Circle ↦ x d)
    (g := equatorBraneParam) p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
      happ
  have hh := congrFun huw d
  change mfderiv _ _ (equatorBraneParam ∘ fun x : Dart E → Circle ↦ x d) p u =
    mfderiv _ _ (equatorBraneParam ∘ fun x : Dart E → Circle ↦ x d) p w at hh
  rw [hd, TauCeti.mfderiv_apply] at hh
  exact equatorParam_injective_derivative (p d) hh

/-- Every actual placed brane parameter has injective differential. The torus statement
holds for an arbitrary smooth placement, independently of its tilt and transversality. -/
theorem placedParam_injective_derivative (g : TorusPlacement E)
    (Y : V2.Label) (p : braneSpace V E Y) :
    Injective (mfderiv (braneModel V E Y) (sphereProductModel (Dart E))
      (placedParam G φ g Y) p) := by
  cases Y with
  | vertex => exact vertexParam_injective_derivative G φ p
  | edge => exact edgeParam_injective_derivative p
  | torus =>
    change Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (g ∘ torusBraneParam) p)
    rw [mfderiv_comp p (g.mdifferentiable (by simp) _)
      (contMDiff_torusBraneParam.mdifferentiableAt (by simp))]
    exact (g.isImmersion.mfderiv_injective (by simp) _).comp
      (torusParam_injective_derivative p)

end JainFirst.Floer.V5.NativeGluing
