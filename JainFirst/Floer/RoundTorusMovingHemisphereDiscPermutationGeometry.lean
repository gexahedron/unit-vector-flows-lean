module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
import all JainFirst.Floer.CliffordTorus

/-! Literal factor relabellings of the original lower Clifford product.
They preserve its actual support, product complex structure, and the
norm of the genuine product differential. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000

local notation "X" => (Fin 3 → UnitSphere)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)

/-- An old factor at `j` becomes the new factor at `σ j`. -/
@[expose] def roundTorusMovingHemisphereDiscPermute {A : Type} (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → A) (j : Fin 3) : A := x (σ.symm j)

local notation "P" => roundTorusMovingHemisphereDiscPermute

/-- Translation of the three vertex indices is a cyclic relabelling. -/
@[expose] def roundTorusMovingHemisphereDiscCycle (i : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.addRight i

@[simp] theorem roundTorusMovingHemisphereDiscCycle_zero (i : Fin 3) :
    roundTorusMovingHemisphereDiscCycle i 0 = i := by
  change 0 + i = i
  exact zero_add i

/-- A real smooth diffeomorphism of the actual indexed sphere product. -/
@[expose] def roundTorusMovingHemisphereDiscPermutation (σ : Equiv.Perm (Fin 3)) :
    X ≃ₘ⟮Iπ,Iπ⟯ X where
  toFun := P σ
  invFun := P σ.symm
  left_inv x := funext fun i ↦ congrArg x (σ.symm_apply_apply i)
  right_inv x := funext fun i ↦ congrArg x (σ.apply_symm_apply i)
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ contMDiff_apply (i := σ.symm i)
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ contMDiff_apply (i := σ i)

local notation "φ" => roundTorusMovingHemisphereDiscPermutation

@[simp] theorem roundTorusMovingHemisphereDiscPermutation_apply (σ : Equiv.Perm (Fin 3)) (x : X) (i : Fin 3) :
    φ σ x i = x (σ.symm i) := by
  unfold roundTorusMovingHemisphereDiscPermutation
  rfl

/-- This is the original unrotated boundary set, not just an isomorphic
new embedded support. -/
theorem roundTorusMovingHemisphereDiscPermutation_mem (σ : Equiv.Perm (Fin 3)) (x : X) :
    x ∈ T ↔ φ σ x ∈ T := by
  change (∀ i, (x i : Vec3) 2 = 0) ↔ ∀ i, (φ σ x i : Vec3) 2 = 0
  simp only [roundTorusMovingHemisphereDiscPermutation_apply]
  exact ⟨fun h i ↦ h (σ.symm i), fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (σ i)⟩

/-- Literal evaluation-point transport on the same Clifford torus. -/
@[expose] def roundTorusMovingHemisphereDiscPermutationPoint (σ : Equiv.Perm (Fin 3))
    (p : T) : T := ⟨φ σ p.val, (roundTorusMovingHemisphereDiscPermutation_mem σ p.val).1 p.property⟩

/-- The actual target differential is the same factor permutation. -/
theorem roundTorusMovingHemisphereDiscPermutation_mfderiv (σ : Equiv.Perm (Fin 3))
    (x : X) (v : TangentSpace Iπ x) (i : Fin 3) :
    mfderiv Iπ Iπ (φ σ) x v i = v (σ.symm i) := by
  have e (j : Fin 3) : (fun y : X ↦ φ σ y j) = fun y ↦ y (σ.symm j) :=
    funext fun y ↦ roundTorusMovingHemisphereDiscPermutation_apply σ y j
  have h (j : Fin 3) : MDifferentiableAt Iπ (𝓡 2) (fun y : X ↦ φ σ y j) x := by
    rw [e]
    exact (TauCeti.hasMFDerivAt_apply (σ.symm j) x).mdifferentiableAt
  rw [TauCeti.mfderiv_pi h]
  change mfderiv Iπ (𝓡 2) (fun y : X ↦ φ σ y i) x v = _
  rw [e]
  exact DFunLike.congr_fun (TauCeti.hasMFDerivAt_apply (σ.symm i) x).mfderiv v

/-- Exact norm preservation in the tangent model specified by the endpoint
predicate, so the two-sided original frame constant is unchanged. -/
theorem roundTorusMovingHemisphereDiscPermutation_mfderiv_norm (σ : Equiv.Perm (Fin 3))
    (x : X) (v : TangentSpace Iπ x) :
    ‖tangentSpaceCastModel Iπ (φ σ x) (mfderiv Iπ Iπ (φ σ) x v)‖ =
      ‖tangentSpaceCastModel Iπ x v‖ := by
  let w : E := mfderiv Iπ Iπ (φ σ) x v
  let v₀ : E := tangentSpaceCastModel Iπ x v
  have h (i : Fin 3) : w i = v₀ (σ.symm i) := roundTorusMovingHemisphereDiscPermutation_mfderiv σ x v i
  change ‖w‖ = ‖v₀‖
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v₀)).2
    intro j
    rw [h]
    exact norm_le_pi_norm v₀ (σ.symm j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro j
    have H := norm_le_pi_norm w (σ j)
    rwa [h, Equiv.symm_apply_apply] at H

/-- The factor permutation intertwines the genuine globally round complex
structure, not a separately supplied comparison structure. -/
theorem roundTorusMovingHemisphereDiscPermutation_pullback (σ : Equiv.Perm (Fin 3)) :
    J₀ = SmoothAlmostComplexStructure.pullback (φ σ) J₀ := by
  ext x v
  apply ((φ σ).isInvertible_mfderiv (x := x) (by simp)).injective
  rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply]
  funext i
  rw [roundTorusMovingHemisphereDiscPermutation_mfderiv,
    roundTorusMovingHemisphereDiscPotentialStructure_apply,
    roundTorusMovingHemisphereDiscPotentialStructure_apply,
    roundTorusMovingHemisphereDiscPermutation_mfderiv,
    roundTorusMovingHemisphereDiscPermutation_apply]

end JainFirst.NativeInterface.V2
