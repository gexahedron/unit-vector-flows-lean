module

public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Native.BlockGDiscCoordinates
import Mathlib.Tactic.FinCases

/-! Regroup the actual original three equators from the indexed sphere
product into the nested `TrineProduct` of the prescribed-height pair.
Both tangent norms and the literal complex structure are preserved. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 115000

local notation "X" => (Fin 3 → UnitSphere)
local notation "T" => cliffordTorus (Fin 3)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => triangleModel
local notation "φ" => coordinateDiffeomorph
local notation "Jπ" => potentialProductStructure (Fin 3)
local notation "J₃" => triangleProductStructure
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Eπ" => (Fin 3 → F)
local notation "E₃" => (F × (F × F))

@[expose] def roundTorusMovingHemisphereDiscTupleLinearModel (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (Fin 3 → V) ≃ₗᵢ[ℝ] (V × (V × V)) where
  toFun x := (x 0, x 1, x 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change max ‖x 0‖ (max ‖x 1‖ ‖x 2‖) = ‖x‖
    refine le_antisymm (max_le (norm_le_pi_norm x 0) (max_le (norm_le_pi_norm x 1)
      (norm_le_pi_norm x 2))) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_)
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The constant real fibre-coordinate regrouping is an actual isometry. -/
@[expose] def roundTorusMovingHemisphereDiscTupleLinear : Eπ ≃ₗᵢ[ℝ] E₃ := roundTorusMovingHemisphereDiscTupleLinearModel F

local notation "R" => roundTorusMovingHemisphereDiscTupleLinear

/-- The model cast of the actual manifold derivative is the literal regrouping. -/
theorem roundTorusMovingHemisphereDiscTuple_mfderiv (x : X) (v : TangentSpace Iπ x) :
    tangentSpaceCastModel I₃ (φ x) (mfderiv Iπ I₃ φ x v) =
      R (tangentSpaceCastModel Iπ x v) := by
  change (mfderiv Iπ I₃ toTuple x v : E₃) = _
  rw [toTuple_derivative]
  rfl

/-- `coordinateDiffeomorph` carries the actual indexed Clifford torus onto
exactly the existing `globalEquators` support, not a surrogate trine label. -/
theorem roundTorusMovingHemisphereDiscTuple_mem (x : X) : x ∈ T ↔ φ x ∈ globalEquators := by
  rw [globalEquators_eq_nativeLabels]
  exact (toTuple_mem_nativeLabels true x).symm

/-- The regrouping gives the actual fixed round triangle structure, rather
than an independent complex structure with a comparison assumption. -/
theorem roundTorusMovingHemisphereDiscTuple_pullback :
    Jπ = SmoothAlmostComplexStructure.pullback φ J₃ := by
  have h : φ = JainFirst.Native.BlockG.triangleCoordinates := Diffeomorph.ext (fun _ ↦ rfl)
  rw [h]
  exact JainFirst.Native.BlockG.pullback_triangleProductStructure.symm

local notation "ht" => roundTorusMovingHemisphereDiscTuple_mem

/-- Exact forward pair map on integral relative disc classes. -/
@[expose] def roundTorusMovingHemisphereDiscTupleClass (α : DiscClass T) : DiscClass globalEquators :=
  roundDiscHamiltonianTransportClass φ ht α

/-- Read the class back on the actual indexed pair using the actual inverse. -/
@[expose] def roundTorusMovingHemisphereDiscTuplePreimageClass (γ : DiscClass globalEquators) : DiscClass T :=
  roundDiscHamiltonianTransportClass (φ).symm (roundDisc_ham_inverseMem φ ht) γ

/-- The three-factor boundary Maslov pairing on the literal nested label. -/
@[expose] def roundTorusMovingHemisphereDiscGlobalEquatorMaslov (γ : DiscClass globalEquators) : ℤ :=
  Torus.maslov (roundTorusMovingHemisphereDiscTuplePreimageClass γ)

/-- The original round Maslov index is preserved on the actual integral image. -/
theorem roundTorusMovingHemisphereDiscTupleMaslov_class (α : DiscClass T) :
    roundTorusMovingHemisphereDiscGlobalEquatorMaslov (roundTorusMovingHemisphereDiscTupleClass α) =
      Torus.maslov α :=
  congrArg Torus.maslov (roundDisc_ham_inverseClass φ ht α)

/-- The forward and inverse relative pair maps cancel on all nested classes. -/
theorem roundTorusMovingHemisphereDiscTupleClass_preimage (γ : DiscClass globalEquators) :
    roundTorusMovingHemisphereDiscTupleClass (roundTorusMovingHemisphereDiscTuplePreimageClass γ) = γ :=
  roundDisc_ham_inverseClass (φ).symm (roundDisc_ham_inverseMem φ ht) γ

end JainFirst.NativeInterface.V2
