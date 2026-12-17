module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-!
# Ambient frames from rotation fields (no tail formula)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
frame layer (PLAN.txt, obstacle O3).

The published ambient frame of a sphere-product strip, `continuationRetainedCertFrameSphereProduct u T`,
is built from a `StripProductTransport u`, whose per-dart `SphereStripTransport`s carry a tail
formula in terms of the columns of `u` itself. The frame of a breaking preglue is spliced from
transports of the STRAIGHTENED pieces and rotated back by the chord flow; such a rotation field has
no tail formula for the unstraightened preglue. Only the matrices, their orthogonality, the transport
of the midpoint value and smoothness enter the frame, so:

* `RotationField u`: per dart a continuous field of rotation matrices on the compactified square,
  carrying `u (½, ½)` to `u q` and smooth on the closed strip (no tail formula);
* `RotationField.ofStripProductTransport`: every strip product transport is one;
* `RotationField.ambientFrame`: the actual ambient frame `CobordismFixedBoundaryAmbientFrame` of the
  sphere-product inclusion, with matrix `G (matrices q)` for the FIXED continuous linear map
  `G = continuationRetainedReadProductRotation (u (½, ½))` (linear in the matrices);
* `norm_fderivWithin_ambientFrame_matrix_le`: the strip derivative of the frame matrix is bounded by
  `‖readMap (u (½, ½))‖` times that of the rotation matrices — the bound that is made uniform in the neck length.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "SO₃" => (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

variable {D : Type} [Fintype D]

local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → R²)

/-- A field of rotation matrices along a compactified sphere-product strip: per dart, continuous on
the compactified square, special orthogonal, carrying the midpoint value to the value at every point,
and smooth on the closed strip. No tail formula is required. -/
structure RotationField (u : C(Square, D → UnitSphere)) where
  /-- The rotation matrices. -/
  matrix : D → C(Square, M₃)
  orthogonal : ∀ d q, matrix d q ∈ SO₃
  /-- Each matrix carries the midpoint value to the value at the point. -/
  transport : ∀ d q, matrix d q *ᵥ ofLp (u (mid, mid) d : Vec3) = ofLp (u q d : Vec3)
  smooth : ∀ d, ContDiffOn ℝ ∞
    (fun z : Point ↦ matrix d (stripParameter z.1, chordParameter z.2)) closedStrip

namespace RotationField

variable {u : C(Square, D → UnitSphere)} (F : RotationField u)

private theorem stripSphereCoordinate_apply' (d : D) (q : Square) :
    stripSphereCoordinate u d q = u q d := rfl

/-- Every strip product transport is a rotation field. -/
def ofStripProductTransport (T : StripProductTransport u) : RotationField u where
  matrix d := (T.coords d).matrix
  orthogonal d q := (T.coords d).orthogonal q
  transport d q := by
    have h := (T.coords d).transport q
    rwa [stripSphereCoordinate_apply', stripSphereCoordinate_apply'] at h
  smooth d := (T.coords d).smooth

/-- All matrices at one point. -/
def matrixMap : C(Square, D → M₃) :=
  ⟨fun q d ↦ F.matrix d q, continuous_pi fun d ↦ (F.matrix d).continuous⟩

theorem matrixMap_smooth :
    ContDiffOn ℝ ∞ (fun w : Point ↦ F.matrixMap (stripParameter w.1, chordParameter w.2))
      closedStrip :=
  contDiffOn_pi.2 fun d ↦ F.smooth d

/-- The rotations at one point. -/
def rotations (q : Square) (d : D) : SO₃ := ⟨F.matrix d q, F.orthogonal d q⟩

/-- The product rotation carries the midpoint value to the value at the point. -/
theorem rotation_base_eq (q : Square) :
    TiltedTorus.productRotation (F.rotations q) (u (mid, mid)) = u q := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [show TiltedTorus.productRotation (F.rotations q) (u (mid, mid)) d =
      TiltedTorus.sphereRotation (F.rotations q d) (u (mid, mid) d) from rfl,
    TiltedTorus.sphereRotation_coordinates]
  exact F.transport d q

/-- The tangent frame at a point: the differential of the product rotation on the fixed model tangent
at the midpoint. -/
def tangentFromModel (q : Square) : Fibre ≃L[ℝ] TangentSpace Iₛ (u q) :=
  ((tangentSpaceCastModel Iₛ (u (mid, mid))).symm.trans
    ((TiltedTorus.productRotation (F.rotations q)).mfderivToContinuousLinearEquiv
      (by simp) (u (mid, mid)))).trans
    (tangentSpaceCast Iₛ _ (u q))

theorem tangentFromModel_apply (q : Square) (v : Fibre) :
    F.tangentFromModel q v = tangentSpaceCast Iₛ _ (u q)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation (F.rotations q)) (u (mid, mid))
        ((tangentSpaceCastModel Iₛ (u (mid, mid))).symm v)) := by
  rw [tangentFromModel, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  congr 1
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

/-- The ambient image of the tangent frame is the matrix action on the fixed tangent at the
midpoint. -/
theorem ambient_apply (q : Square) (x : Fibre) (d : D) :
    ofLp ((mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (u q)
      (F.tangentFromModel q x)) d) = F.matrixMap q d *ᵥ sphereRawTangent (u (mid, mid) d) (x d) := by
  rw [sphereProductInclusion_mfderiv_apply]
  change sphereRawTangent (u q d) (F.tangentFromModel q x d) = _
  have hp := congrFun (F.rotation_base_eq q) d
  have hd := TiltedTorus.mfderiv_productRotation (F.rotations q) (u (mid, mid))
    ((tangentSpaceCastModel Iₛ (u (mid, mid))).symm x) d
  have hframe : (F.tangentFromModel q x d : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (F.rotations q d))
        (u (mid, mid) d) (x d) : EuclideanSpace ℝ (Fin 2)) := by
    rw [tangentFromModel_apply]
    exact hd
  rw [hframe, ← hp]
  exact sphereRawTangent_sphereRotation _ _ _

/-- **The ambient frame of a rotation field.** Its matrix is the fixed linear map
`continuationRetainedReadProductRotation (u (½, ½))` applied to the rotation matrices. -/
def ambientFrame : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u
    where
  frame := F.tangentFromModel
  matrix := (⟨continuationRetainedReadProductRotation (u (mid, mid)),
    (contDiff_continuationRetainedReadProductRotation (u (mid, mid))).continuous⟩ :
      C(D → M₃, Fibre →L[ℝ] D → Vec3)).comp F.matrixMap
  matrix_eq q v := by
    have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [he]
    funext d
    apply ofLp_injective (p := 2)
    change ofLp (continuationRetainedReadRotation (u (mid, mid) d) (F.matrixMap q d) (v d)) = _
    rw [continuationRetainedReadRotation_apply, F.ambient_apply]
  matrix_smooth :=
    (contDiff_continuationRetainedReadProductRotation (u (mid, mid))).comp_contDiffOn
      F.matrixMap_smooth

theorem ambientFrame_matrix (q : Square) :
    F.ambientFrame.matrix q = continuationRetainedReadProductRotation (u (mid, mid)) (F.matrixMap q) :=
  rfl

/-- The fixed linear map reading the frame matrix from the rotation matrices (it depends only on
the midpoint value `p`). -/
def readMap (p : D → UnitSphere) : (D → M₃) →L[ℝ] (Fibre →L[ℝ] D → Vec3) :=
  LinearMap.toContinuousLinearMap
    { toFun := continuationRetainedReadProductRotation p
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun v ↦ funext fun d ↦
        ofLp_injective (p := 2) (by
          change ofLp (continuationRetainedReadRotation (p d) (A d + B d) (v d)) =
            ofLp (continuationRetainedReadRotation (p d) (A d) (v d) +
              continuationRetainedReadRotation (p d) (B d) (v d))
          rw [ofLp_add, continuationRetainedReadRotation_apply, continuationRetainedReadRotation_apply,
            continuationRetainedReadRotation_apply, Matrix.add_mulVec])
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun v ↦ funext fun d ↦
        ofLp_injective (p := 2) (by
          change ofLp (continuationRetainedReadRotation (p d) (c • A d) (v d)) =
            ofLp (c • continuationRetainedReadRotation (p d) (A d) (v d))
          rw [ofLp_smul, continuationRetainedReadRotation_apply, continuationRetainedReadRotation_apply,
            Matrix.smul_mulVec]) }

theorem readMap_apply (p : D → UnitSphere) (A : D → M₃) :
    readMap p A = continuationRetainedReadProductRotation p A := rfl

/-- **The derivative bound.** On the closed strip the strip derivative of the frame matrix is at most
`‖readMap‖` times that of the rotation matrices; `readMap` depends only on the midpoint value. -/
theorem norm_fderivWithin_ambientFrame_matrix_le {z : Point} (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ (stripMap F.ambientFrame.matrix) closedStrip z‖ ≤
      ‖readMap (u (mid, mid))‖ * ‖fderivWithin ℝ (stripMap F.matrixMap) closedStrip z‖ := by
  have hU : UniqueDiffWithinAt ℝ closedStrip z := by
    have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext (fun w ↦ by simp [closedStrip])
    rw [he] at hz ⊢
    exact (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) z hz
  have hdiff : DifferentiableWithinAt ℝ (stripMap F.matrixMap) closedStrip z :=
    (F.matrixMap_smooth.differentiableOn (by simp) z hz).congr (fun _ _ ↦ rfl) rfl
  have heq : stripMap F.ambientFrame.matrix = readMap (u (mid, mid)) ∘ stripMap F.matrixMap := rfl
  have hD := ((readMap (u (mid, mid))).hasFDerivAt.comp_hasFDerivWithinAt z
    hdiff.hasFDerivWithinAt).fderivWithin hU
  rw [heq, hD]
  exact (readMap (u (mid, mid))).opNorm_comp_le _

end RotationField

end JainFirst.Unconditional.ContinuationBreakingFrames
