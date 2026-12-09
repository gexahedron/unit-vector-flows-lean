module

public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.TiltedTorusRotations
import all JainFirst.DeterminantSquareSection
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Pi

/-! The complex derivative of the native sphere rotations in the round tangent core. -/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus JainFirst.Unconditional.Polygon.Index
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {D : Type} [Fintype D]

local notation "M" => (D → UnitSphere)
local notation "N" => (D → OnePoint ℂ)
local notation "F" => (D → ℂ)
local notation "Iℂ" => 𝓘(ℂ, F)
local notation "Iℝ" => 𝓘(ℝ, F)
local notation "Iₛ" => sphereProductModel D

/-- A product of the actual round rotations in the holomorphic coordinates. -/
def roundRiemannRotation (g : D → SO₃) : N ≃ₘ⟮Iℂ, Iℂ⟯ N where
  toFun p i := projectiveRotation (g i) • p i
  invFun p i := (projectiveRotation (g i))⁻¹ • p i
  left_inv p := funext fun i ↦ inv_smul_smul _ (p i)
  right_inv p := funext fun i ↦ smul_inv_smul _ (p i)
  contMDiff_toFun := by
    rw [← pi_self_model ℂ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (projectiveRotation (g i))).comp contMDiff_apply
  contMDiff_invFun := by
    rw [← pi_self_model ℂ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (projectiveRotation (g i))⁻¹).comp contMDiff_apply

theorem roundRiemannRotation_conjugates (g : D → SO₃) :
    potentialSphereCoordinates D ∘ productRotation g =
      roundRiemannRotation g ∘ potentialSphereCoordinates D := by
  funext p i
  simp only [Function.comp_apply]
  rw [potentialSphereCoordinates_apply,
    show (productRotation g p) i = sphereRotation (g i) (p i) from rfl,
    show roundRiemannRotation g (potentialSphereCoordinates D p) i =
      projectiveRotation (g i) • (potentialSphereCoordinates D p i) from rfl,
    potentialSphereCoordinates_apply]
  simp only [← roundRiemannSphere_symm_apply]
  exact sphereCoordinates.symm_apply_apply _

/-- The native rotation acts by this complex-linear equivalence on each round fibre. -/
def roundRotationComplexDerivative (g : D → SO₃) (p : M) : F ≃L[ℂ] F :=
  (roundRiemannRotation g).mfderivToContinuousLinearEquiv (by simp) (potentialSphereCoordinates D p)

private theorem roundRiemannRotation_real_derivative (g : D → SO₃) (x : N) :
    mfderiv Iℝ Iℝ (roundRiemannRotation g) x =
      (mfderiv Iℂ Iℂ (roundRiemannRotation g) x).restrictScalars ℝ := by
  ext v
  exact DFunLike.congr_fun
    (((roundRiemannRotation g).mdifferentiable (by simp) x).mfderiv_restrictScalars ℝ) v

/-- The real derivative of a rotated parametrization has the rotated tangent image. -/
theorem roundRotationComplexDerivative_range {W H X : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    [TopologicalSpace X] [ChartedSpace H X] {J : ModelWithCorners ℝ W H}
    (g : D → SO₃) {f : X → M} {x : X} (hf : MDifferentiableAt J Iₛ f x) :
    (mfderiv J Iℝ (potentialSphereCoordinates D ∘ productRotation g ∘ f) x).toLinearMap.range =
      ((mfderiv J Iℝ (potentialSphereCoordinates D ∘ f) x).toLinearMap.range).map
        ((roundRotationComplexDerivative g (f x)).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  have he : potentialSphereCoordinates D ∘ productRotation g ∘ f =
      roundRiemannRotation g ∘ (potentialSphereCoordinates D ∘ f) := by
    rw [← Function.comp_assoc, roundRiemannRotation_conjugates, Function.comp_assoc]
  have haux : MDifferentiableAt J Iℝ (potentialSphereCoordinates D ∘ f) x :=
    ((potentialSphereCoordinates D).mdifferentiable (by simp) (f x)).comp x hf
  have hg : MDifferentiableAt Iℝ Iℝ (roundRiemannRotation g) (potentialSphereCoordinates D (f x)) :=
    ((roundRiemannRotation g).mdifferentiable (by simp) _).restrictScalars ℝ
  have hd : (roundRotationComplexDerivative g (f x)).toContinuousLinearMap =
      (mfderiv Iℂ Iℂ (roundRiemannRotation g) (potentialSphereCoordinates D (f x)) : F →L[ℂ] F) :=
    (roundRiemannRotation g).mfderivToContinuousLinearEquiv_coe (by simp)
  rw [he, mfderiv_comp x hg haux, roundRiemannRotation_real_derivative]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  exact congrArg (fun B : F →L[ℂ] F => Submodule.map (B.restrictScalars ℝ).toLinearMap
    ((mfderiv J Iℝ (potentialSphereCoordinates D ∘ f) x).toLinearMap.range)) hd.symm

private theorem continuous_pullbackCore_column_iff {B X Y E ι : Type}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : VectorBundleCore ℂ B E ι) (e : C(X, B)) (u : C(Y, X)) (v : Y → E) :
    Continuous (fun z ↦ (⟨u z, v z⟩ : (pullbackBundleCore C e).TotalSpace)) ↔
      Continuous (fun z ↦ (⟨e (u z), v z⟩ : C.TotalSpace)) := by
  have he : Continuous (fun z ↦ e (u z)) := e.continuous.comp u.continuous
  simp only [continuous_iff_continuousAt, FiberBundle.continuousAt_totalSpace]
  have h₁ (z : Y) : trivializationAt E (pullbackBundleCore C e).Fiber (u z) =
      (pullbackBundleCore C e).localTriv (C.indexAt (e (u z))) := rfl
  have h₂ (z : Y) : trivializationAt E C.Fiber (e (u z)) = C.localTriv (C.indexAt (e (u z))) := rfl
  simp only [h₁, h₂, VectorBundleCore.localTriv_apply, u.continuous.continuousAt, he.continuousAt,
    true_and]
  rfl

/-- Continuous columns of a round tangent frame stay continuous in the same core after
applying the actual native rotation and its complex derivative. -/
theorem roundComplexTangentCore_continuous_rotation {X : Type} [TopologicalSpace X]
    (g : D → SO₃) (u : C(X, M)) (v : X → F)
    (hv : Continuous (fun z ↦ (⟨u z, v z⟩ : (roundComplexTangentCore D).TotalSpace))) :
    Continuous (fun z ↦ (⟨productRotation g (u z), roundRotationComplexDerivative g (u z) (v z)⟩ :
      (roundComplexTangentCore D).TotalSpace)) := by
  let e : C(M, N) := ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
  let C₀ := tangentBundleCore Iℂ N
  let u' : C(X, M) := ⟨productRotation g ∘ u, (productRotation g).continuous.comp u.continuous⟩
  have hu : Continuous (fun z ↦ (⟨e (u z), v z⟩ : C₀.TotalSpace)) :=
    (continuous_pullbackCore_column_iff C₀ e u v).mp hv
  apply (continuous_pullbackCore_column_iff C₀ e u' _).mpr
  apply ((roundRiemannRotation g).contMDiff.continuous_tangentMap (by simp)).comp hu |>.congr
  intro z
  have hp := congrFun (roundRiemannRotation_conjugates g) (u z)
  change (⟨roundRiemannRotation g (e (u z)), mfderiv Iℂ Iℂ (roundRiemannRotation g) (e (u z)) (v z)⟩ :
      C₀.TotalSpace) = ⟨e (u' z), roundRotationComplexDerivative g (u z) (v z)⟩
  have hd := DFunLike.congr_fun
    ((roundRiemannRotation g).mfderivToContinuousLinearEquiv_coe (x := e (u z)) (by simp)) (v z)
  exact TotalSpace.ext hp.symm (heq_of_eq hd.symm)

end JainFirst.Native.Slice.Block
