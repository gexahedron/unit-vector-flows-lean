module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Native.BlockF2Branes
import all Mathlib.Geometry.Manifold.Diffeomorph
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Native.BlockFTangents
import all JainFirst.EquatorRelativeArea
import all JainFirst.TiltedTorusRotations

/-! Indexed physical geometry for the literal unrotated lower Clifford
brane and the paper's actual globally round indexed complex structure. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℝπ" => 𝓘(ℝ, Fin 3 → ℂ)
local notation "T" => cliffordTorus (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "S" => TiltedTorus.sphereCoordinates
local notation "J" => TiltedTorus.sphereStructure
local notation "J₀" => potentialProductStructure (Fin 3)

theorem roundTorusMovingHemisphereDiscLower_support : (B).support = T := by
  rw [lowerBrane_support]
  ext p
  simp [TiltedTorus.vertexTorus, TiltedTorus.circle, cliffordTorus, Fin.forall_fin_succ]

private theorem roundTorusMovingHemisphereDiscSlopeZero_apply (p : UnitSphere) :
    TiltedTorus.sphereRotation (TiltedTorus.slopeRotation 0) p = p := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  have h := congrFun (TiltedTorus.slopeRotation_apply 0 p) i
  fin_cases i <;> simpa [TiltedTorus.cosine] using h

/-- Literal coordinate of the fixed lower brane inclusion, not an arbitrary
parametrization of an embedded subset with the same carrier. -/
theorem roundTorusMovingHemisphereDiscLower_embedding_apply (p : Fin 3 → Circle) (i : Fin 3) :
    (B).embedding p i = (roundDiscSphereEquatorPoint (p i)).val := by
  have h : (![0, (0 : ℝ), -(0 : ℝ)] i) = 0 := by fin_cases i <;> norm_num
  change TiltedTorus.sphereRotation (TiltedTorus.slopeRotation (![0, (0 : ℝ), -(0 : ℝ)] i))
    (equatorBraneParam (p i)) = _
  rw [h, roundTorusMovingHemisphereDiscSlopeZero_apply]
  change OnePoint.homeomorphSphere ((p i : ℂ) : OnePoint ℂ) = S ((p i : ℂ) : OnePoint ℂ)
  exact (roundRiemannSphere_apply _).symm

/-- The factorwise derivative of the literal rounded lower brane. -/
theorem roundTorusMovingHemisphereDiscLower_mfderiv_apply (p : Fin 3 → Circle)
    (v : TangentSpace LowerModel p) (i : Fin 3) :
    mfderiv LowerModel Iπ (lowerParam (0 : ℝ)) p v i =
      mfderiv (𝓡 1) (𝓡 2) (fun u : Circle ↦ (roundDiscSphereEquatorPoint u).val) (p i) (v i) := by
  let e : Circle → UnitSphere := fun u ↦ (roundDiscSphereEquatorPoint u).val
  have he : ContMDiff (𝓡 1) (𝓡 2) ∞ e := by
    exact contMDiff_roundTorusMovingHemisphereDiscSpherePoint.comp (contMDiff_coe_sphere (n := 1))
  have hh := (TauCeti.hasMFDerivAt_pi (fun i ↦
    ((he (p i)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (TauCeti.hasMFDerivAt_apply i p))).mfderiv
  have h : lowerParam 0 = (fun q : Fin 3 → Circle ↦ fun i ↦ e (q i)) :=
    funext fun q ↦ funext (roundTorusMovingHemisphereDiscLower_embedding_apply q)
  rw [h]
  exact congrFun (DFunLike.congr_fun hh v) i

/-- The actual lower tangent consists of the three exact embedded circle
directions, at the same unique literal carrier point. -/
theorem roundTorusMovingHemisphereDiscLower_tangent (a : Fin 3 → Circle)
    (v : TangentSpace Iπ ((B).embedding a)) :
    (B).TangentAt ((B).embedding a) v ↔ ∀ i,
      v i ∈ (mfderiv (𝓡 1) (𝓡 2)
        (fun u : Circle ↦ (roundDiscSphereEquatorPoint u).val) (a i)).range := by
  have he : Injective (B).embedding := by
    intro b c h
    funext j
    have hj := congrFun h j
    rw [roundTorusMovingHemisphereDiscLower_embedding_apply, roundTorusMovingHemisphereDiscLower_embedding_apply] at hj
    apply Subtype.ext
    apply OnePoint.coe_injective
    exact (S).injective hj
  constructor
  · rintro ⟨b, hb, _, ⟨w, hw⟩, h⟩ i
    have hz : b = a := he hb
    subst b
    refine ⟨w i, ?_⟩
    have h' : (mfderiv LowerModel Iπ (lowerParam (0 : ℝ)) a w : Fin 3 → EuclideanSpace ℝ (Fin 2)) = v := hw.trans h
    rw [← congrFun h' i, roundTorusMovingHemisphereDiscLower_mfderiv_apply]
    rfl
  · intro h
    choose w hw using h
    refine ⟨a, rfl, v, ⟨w, ?_⟩, rfl⟩
    funext i
    change mfderiv LowerModel Iπ (lowerParam (0 : ℝ)) a w i = v i
    rw [roundTorusMovingHemisphereDiscLower_mfderiv_apply]
    exact hw i

private theorem roundTorusMovingHemisphereDiscPotentialCoordinate_derivative (x : Fin 3 → UnitSphere)
    (v : TangentSpace Iπ x) (i : Fin 3) :
    mfderiv Iπ Iℝπ (potentialSphereCoordinates (Fin 3)) x v i =
      mfderiv (𝓡 2) Iℝ (S).symm (x i) (v i) := by
  let e : (Fin 3 → OnePoint ℂ) → OnePoint ℂ := fun z ↦ z i
  let c := potentialSphereCoordinates (Fin 3)
  have he (y : Fin 3 → OnePoint ℂ) :
      HasMFDerivAt Iℝπ Iℝ e y (ContinuousLinearMap.proj i) := by
    change HasMFDerivAt Iℝπ Iℝ (fun z : Fin 3 → OnePoint ℂ ↦ z i) y (ContinuousLinearMap.proj i)
    rw [← pi_self_model ℝ ℂ (Fin 3)]
    exact TauCeti.hasMFDerivAt_apply i y
  have hc : HasMFDerivAt Iπ Iℝπ c x (mfderiv Iπ Iℝπ c x) :=
    (c.mdifferentiable (by simp) x).hasMFDerivAt
  have h₁ := ((he (c x)).comp x hc).mfderiv
  have hp : HasMFDerivAt Iπ (𝓡 2) (fun z : Fin 3 → UnitSphere ↦ z i) x
      (ContinuousLinearMap.proj i) := TauCeti.hasMFDerivAt_apply i x
  have hS : HasMFDerivAt (𝓡 2) Iℝ (S).symm (x i) (mfderiv (𝓡 2) Iℝ (S).symm (x i)) :=
    ((S).symm.mdifferentiable (by simp) (x i)).hasMFDerivAt
  have h₂ := (hS.comp x hp).mfderiv
  have hcomp : e ∘ c = (S).symm ∘ fun z : Fin 3 → UnitSphere ↦ z i := by
    funext y
    change c y i = (S).symm (y i)
    rw [potentialSphereCoordinates_apply]
    exact (roundRiemannSphere_symm_apply _).symm
  rw [hcomp] at h₁
  exact DFunLike.congr_fun (h₁.symm.trans h₂) v

/-- The literal paper round complex structure acts coordinate by
coordinate as the very round structure used in the physical fibre. -/
theorem roundTorusMovingHemisphereDiscPotentialStructure_apply (x : Fin 3 → UnitSphere)
    (v : TangentSpace Iπ x) (i : Fin 3) :
    J₀ x v i = J (x i) (v i) := by
  have hJ := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (potentialSphereCoordinates (Fin 3))
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) (Fin 3 → OnePoint ℂ)) x v
  have hi := congrFun hJ i
  change mfderiv Iπ Iℝπ (potentialSphereCoordinates (Fin 3)) x (J₀ x v) i =
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) (Fin 3 → OnePoint ℂ))
      (potentialSphereCoordinates (Fin 3) x) (mfderiv Iπ Iℝπ (potentialSphereCoordinates (Fin 3)) x v) i at hi
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hi
  change mfderiv Iπ Iℝπ (potentialSphereCoordinates (Fin 3)) x (J₀ x v) i =
    I * mfderiv Iπ Iℝπ (potentialSphereCoordinates (Fin 3)) x v i at hi
  rw [roundTorusMovingHemisphereDiscPotentialCoordinate_derivative,
    roundTorusMovingHemisphereDiscPotentialCoordinate_derivative] at hi
  have hs := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (S).symm (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (x i) (v i)
  change mfderiv (𝓡 2) Iℝ (S).symm (x i) (J (x i) (v i)) = _ at hs
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul] at hs
  let E := (S).symm.mfderivToContinuousLinearEquiv (by simp) (x i)
  have he (w : TangentSpace (𝓡 2) (x i)) :
      E w = mfderiv (𝓡 2) Iℝ (S).symm (x i) w := DFunLike.congr_fun
    (Diffeomorph.mfderivToContinuousLinearEquiv_coe (S).symm (by simp) (x := x i)) w
  exact E.injective ((he _).trans (hi.trans (hs.symm.trans (he _).symm)))

end JainFirst.NativeInterface.V2
