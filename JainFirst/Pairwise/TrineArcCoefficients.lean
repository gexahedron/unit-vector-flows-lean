module

public import JainFirst.Pairwise.TrineArcFibre
public import JainFirst.Pairwise.TrineGlobalStrips
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

@[expose] public noncomputable section

open Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Analysis Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "E" => TrineArcFibre
local notation "K" => trineArcCoordinates
local notation "Point" => (ℝ × ℝ)

/-- The bounded common-angle coordinate of the reference arc. -/
def trineArcBackground (negative : Bool) (ε : ℝ) (hε : 0 < ε) : Point →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact
    (⟨fun z ↦ (flatArc negative ε hε z).1,
      continuous_fst.comp (flatArc negative ε hε).continuous⟩ :
      C(ChordInterval × ChordInterval, ℝ))).compContinuous
    ⟨fun w ↦ (stripParameter w.1, chordParameter w.2),
      (continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)⟩

@[simp] theorem trineArcBackground_apply (negative : Bool) (ε : ℝ) (hε : 0 < ε)
    (w : Point) : trineArcBackground negative ε hε w = arcAngle negative ε w.1 :=
  congrArg Prod.fst (flatArc_finite negative ε hε w.1 (chordParameter w.2))

theorem trineArcBackground_mem (negative : Bool) (ε : ℝ) (hε : 0 < ε) :
    trineArcBackground negative ε hε ∈ boundedCompositionDomain univ :=
  subset_univ _

/-- The constant principal coefficient in the native tangent model. -/
def trineArcPrincipal : E →L[ℝ] E :=
  trineArcCoordinates.symm.toContinuousLinearMap.comp
    (fullLinearJ.toLinearMap.toContinuousLinearMap.comp trineArcCoordinates.toContinuousLinearMap)

@[simp] theorem trineArcPrincipal_coordinates (v : E) :
    K (trineArcPrincipal v) = fullLinearJ (K v) :=
  trineArcCoordinates.apply_symm_apply _

/-- The projection onto the common-angle and momentum coordinates. -/
def trineArcTangentPart : E →L[ℝ] E :=
  trineArcCoordinates.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ Plane (Plane × Plane)).prod 0).comp
      trineArcCoordinates.toContinuousLinearMap)

@[simp] theorem trineArcTangentPart_coordinates (v : E) :
    K (trineArcTangentPart v) = ((K v).1, 0) :=
  trineArcCoordinates.apply_symm_apply _

@[simp] theorem trineArcTangentPart_axisDirection :
    trineArcTangentPart trineArcAxisDirection = trineArcAxisDirection := by
  apply trineArcCoordinates.injective
  simp [trineArcAxis]
  rfl

/-- The zeroth-order part of the pulled-back Floer residual. -/
def trineArcPotential (ε : ℝ) (z : Space) : Space :=
  (balancedForce ε z.1, 0)

theorem trineArcPotential_eq (ε : ℝ) (z : Space) :
    trineArcPotential ε z = -fullLinearJ (balancedVector ε z) := by
  simp [trineArcPotential, balancedForce, balancedVector]
  rfl

theorem trineArcPotential_axis (negative : Bool) (ε s : ℝ) :
    trineArcPotential ε (trineArcAxis (arcAngle negative ε s)) =
      -trineArcAxis (arcSpeed negative ε s) := by
  cases negative
  · simp [trineArcPotential, trineArcAxis, arcAngle, arcSpeed, balancedForce_positive_arc]
    rfl
  · simp [trineArcPotential, trineArcAxis, arcAngle, arcSpeed, balancedForce_negative_arc]
    rfl

/-- Subtract the reference residual to express the equation on displacements
from the moving arc in the affine chart. -/
def trineArcDisplacement (ε : ℝ) (x : ℝ × E) : E :=
  trineArcCoordinates.symm (trineArcPotential ε (trineArcAxis x.1 + K x.2)
    - trineArcPotential ε (trineArcAxis x.1))

@[simp] theorem trineArcDisplacement_zero (ε q : ℝ) : trineArcDisplacement ε (q, 0) = 0 := by
  simp [trineArcDisplacement]

theorem contDiff_trineArcDisplacement (ε : ℝ) : ContDiff ℝ ∞ (trineArcDisplacement ε) := by
  have hK : ContDiff ℝ ∞ (K : E → Space) := trineArcCoordinates.toContinuousLinearMap.contDiff
  have hKi : ContDiff ℝ ∞ (trineArcCoordinates.symm : Space → E) :=
    trineArcCoordinates.symm.toContinuousLinearMap.contDiff
  unfold trineArcDisplacement trineArcPotential trineArcAxis balancedForce
  fun_prop

theorem hasFDerivAt_trineArcDisplacement (negative : Bool) (ε s : ℝ) :
    HasFDerivAt (fun v ↦ trineArcDisplacement ε (arcAngle negative ε s, v))
      ((ε * Real.tanh (ε * s)) • trineArcTangentPart) 0 := by
  let q := arcAngle negative ε s
  have hforce : HasFDerivAt (balancedForce ε)
      ((ε * Real.tanh (ε * s)) • ContinuousLinearMap.id ℝ Plane) (q, 0) := by
    cases negative
    · exact hasFDerivAt_balancedForce_positive_arc ε s
    · exact hasFDerivAt_balancedForce_negative_arc ε s
  have hpot := (hforce.comp (trineArcAxis q)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := trineArcAxis q))).prodMk
      (hasFDerivAt_const (0 : Plane × Plane) (trineArcAxis q))
  change HasFDerivAt (trineArcPotential ε) _ (trineArcAxis q) at hpot
  have hshift :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt (x := (0 : E))).const_add
      (trineArcAxis q)
  have he : trineArcAxis q + K 0 = trineArcAxis q := by rw [map_zero, add_zero]
  have hpot' := hpot
  rw [← he] at hpot'
  have h := trineArcCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E)
    ((hpot'.comp (0 : E) hshift).sub_const (trineArcPotential ε (trineArcAxis q)))
  change HasFDerivAt (fun v ↦ trineArcDisplacement ε (arcAngle negative ε s, v)) _ 0 at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  let c := ε * Real.tanh (ε * s)
  change c • trineArcCoordinates.symm ((K v).1, 0) =
    trineArcCoordinates.symm (c • (K v).1, 0)
  rw [← map_smul trineArcCoordinates.symm]
  exact congrArg trineArcCoordinates.symm (Prod.ext rfl (smul_zero c))

/-- In the moving coordinates the reference velocity cancels the reference
force, leaving the displacement equation on the actual fibre. -/
theorem trineArc_displacement_residual (negative : Bool) (ε s : ℝ) (v ds dt : E) :
    K (ds + trineArcPrincipal dt + trineArcDisplacement ε (arcAngle negative ε s, v)) =
      trineArcAxis (arcSpeed negative ε s) + K ds +
        fullLinearJ (K dt -
          balancedVector ε (trineArcAxis (arcAngle negative ε s) + K v)) := by
  simp only [map_add, trineArcPrincipal_coordinates, trineArcDisplacement,
    trineArcCoordinates.apply_symm_apply,
    trineArcPotential_axis, trineArcPotential_eq ε (_ + _), sub_neg_eq_add]
  rw [show ∀ x y : Space, fullLinearJ (x - y) = fullLinearJ x - fullLinearJ y from
    fun x y ↦ map_sub fullLinearJ.toLinearMap x y]
  abel

end JainFirst.Pairwise.TrineAmbient
