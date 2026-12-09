module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionSphere
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport

/-! Apply the genuine reciprocal round rotation in just the active factor.
The original lower Clifford support, product complex structure and genuine
product tangent norm are all preserved. -/

public noncomputable section

open Complex Function Manifold Matrix Set TauCeti WithLp
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold MatrixGroups Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "X" => (Fin 3 → UnitSphere)
local notation "C" => (Fin 3 → Circle)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "R" => roundTorusMovingHemisphereDiscReciprocalRotation
local notation "rot" => TiltedTorus.sphereRotation

/-- The projective swap is applied only in the actual active factor. -/
@[expose] def roundTorusMovingHemisphereDiscActiveRotations (i j : Fin 3) : SO₃ :=
  if j = i then R else 1

local notation "g" => roundTorusMovingHemisphereDiscActiveRotations

/-- The genuine smooth target diffeomorphism fixing the other two factors. -/
@[expose] def roundTorusMovingHemisphereDiscActiveInversion (i : Fin 3) : X ≃ₘ⟮Iπ,Iπ⟯ X :=
  TiltedTorus.productRotation (g i)

local notation "φ" => roundTorusMovingHemisphereDiscActiveInversion

/-- The exact new intrinsic lower carrier point. -/
@[expose] def roundTorusMovingHemisphereDiscInvertCarrier (i : Fin 3) (a : C) (j : Fin 3) : Circle :=
  if j = i then (a j)⁻¹ else a j

local notation "η" => roundTorusMovingHemisphereDiscInvertCarrier

@[simp] theorem roundTorusMovingHemisphereDiscInvertCarrier_inv (i : Fin 3) (a : C) :
    η i (η i a) = a := by
  funext j
  by_cases h : j = i <;> simp [roundTorusMovingHemisphereDiscInvertCarrier, h]

@[simp] theorem roundTorusMovingHemisphereDiscActiveInversion_active (i : Fin 3) (x : X) :
    φ i x i = rot R (x i) := by
  change rot (g i i) (x i) = _
  rw [show g i i = R by simp [roundTorusMovingHemisphereDiscActiveRotations]]

theorem roundTorusMovingHemisphereDiscActiveInversion_inactive (i j : Fin 3) (x : X) (h : j ≠ i) :
    φ i x j = x j := by
  change rot (g i j) (x j) = _
  rw [show g i j = (1 : SO₃) by simp [roundTorusMovingHemisphereDiscActiveRotations, h]]
  exact roundTorusMovingHemisphereDiscSphereRotation_one (x j)

/-- The literal original embedding intertwines the actual circle inversion
and the round target diffeomorphism. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_embedding (i : Fin 3) (a : C) :
    φ i ((B).embedding a) = (B).embedding (η i a) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [roundTorusMovingHemisphereDiscActiveInversion_active,
      roundTorusMovingHemisphereDiscLower_embedding_apply,
      roundTorusMovingHemisphereDiscReciprocal_circle]
    rw [roundTorusMovingHemisphereDiscLower_embedding_apply]
    simp only [roundTorusMovingHemisphereDiscInvertCarrier, ite_true]
  · rw [roundTorusMovingHemisphereDiscActiveInversion_inactive i j _ h,
      roundTorusMovingHemisphereDiscLower_embedding_apply,
      roundTorusMovingHemisphereDiscLower_embedding_apply]
    simp only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_right h]

/-- The target support is still the actual original lower Clifford torus. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_mem (i : Fin 3) (x : X) :
    x ∈ T ↔ φ i x ∈ T := by
  rw [← roundTorusMovingHemisphereDiscLower_support]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨η i a, (roundTorusMovingHemisphereDiscActiveInversion_embedding i a).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨η i a, (φ i).injective ?_⟩
    exact (roundTorusMovingHemisphereDiscActiveInversion_embedding i (η i a)).trans
      ((congrArg (B).embedding (roundTorusMovingHemisphereDiscInvertCarrier_inv i a)).trans ha)

/-- Literal marked point transport on the same supported carrier. -/
@[expose] def roundTorusMovingHemisphereDiscActiveInversionPoint (i : Fin 3) (p : T) : T :=
  ⟨φ i p.val, (roundTorusMovingHemisphereDiscActiveInversion_mem i p.val).1 p.property⟩

/-- The actual globally round product almost complex structure is unchanged. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_pullback (i : Fin 3) :
    J₀ = SmoothAlmostComplexStructure.pullback (φ i) J₀ :=
  (TiltedTorus.pullback_productRotation_J₀ (g i)).symm

/-- The genuine tangent model keeps the same norm, with no supplied fit
constant or altered physical frame. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_mfderiv_norm (i : Fin 3)
    (x : X) (v : TangentSpace Iπ x) :
    ‖tangentSpaceCastModel Iπ (φ i x) (mfderiv Iπ Iπ (φ i) x v)‖ =
      ‖tangentSpaceCastModel Iπ x v‖ := by
  let w : E := tangentSpaceCastModel Iπ (φ i x) (mfderiv Iπ Iπ (φ i) x v)
  let u : E := tangentSpaceCastModel Iπ x v
  have h (j : Fin 3) : ‖w j‖ = ‖u j‖ := by
    have H := norm_cast_mfderiv_sphereRotation (g i j) (x j) (v j)
    have hd : w j = tangentSpaceCastModel (𝓡 2) (rot (g i j) (x j))
        (mfderiv (𝓡 2) (𝓡 2) (rot (g i j)) (x j) (v j)) :=
      TiltedTorus.mfderiv_productRotation (g i) x v j
    exact (congrArg norm hd).trans H
  change ‖w‖ = ‖u‖
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j ↦
      (h j).le.trans (norm_le_pi_norm u j)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j ↦
      (h j).symm.le.trans (norm_le_pi_norm w j)

end JainFirst.NativeInterface.V2
