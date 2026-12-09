module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.TiltedTorusRotations

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (ℝ × (Raw × Rot))
local notation "Q" => (ChordInterval × (D → SO₃))

/-- The simultaneous rotations and time of one actual native midpoint.
The raw centre is rotated by the same rotations as the fibre, so the
compact parameter space never introduces a spurious normal direction. -/
def nativeDiscMidpointFeatures (p : Pt) : C(Q, Features) := by
  have hR (d : D) : Continuous (fun q : Q ↦ (q.2 d : M₃)) :=
    continuous_subtype_val.comp ((continuous_apply d).comp continuous_snd)
  have hX (d : D) : Continuous (fun q : Q ↦
      (q.2 d : M₃) *ᵥ ofLp (p d : Vec3)) :=
    (contDiff_mulVec_three (n := ∞)).continuous.comp ((hR d).prodMk continuous_const)
  exact ⟨fun q ↦ (q.1, (fun d ↦ (q.2 d : M₃) *ᵥ ofLp (p d : Vec3)),
      fun d ↦ (q.2 d : M₃)),
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_pi hX).prodMk (continuous_pi hR))⟩

theorem nativeDiscMidpointFeatures_centre (p : Pt) (q : Q) :
    (nativeDiscMidpointFeatures p q).2.1 =
      fun d ↦ ofLp (TiltedTorus.productRotation q.2 p d : Vec3) := by
  exact funext fun d ↦ (TiltedTorus.sphereRotation_coordinates (q.2 d) (p d)).symm

/-- Read the actual tangent at the shared native midpoint. The model
identification is exactly the one already used by the physical tube. -/
def nativeDiscMidpointRawDirection (p : Pt) : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun y : UnitSphere ↦ (y : Vec3)) (p d)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ (Fin 2)) d).comp
          (tangentSpaceCastModel Iₛ p).symm.toContinuousLinearMap))

/-- Apply the literal ambient matrix family and do not change the source
or target chart normalization. -/
def nativeDiscMidpointRotatedDirection (p : Pt) (R : Rot) (v : Fibre) : Raw :=
  fun d ↦ R d *ᵥ nativeDiscMidpointRawDirection p v d

theorem contDiff_nativeDiscMidpointRotatedDirection {k : ℕ∞ω} (p : Pt) :
    ContDiff ℝ k (fun q : Rot × Fibre ↦ nativeDiscMidpointRotatedDirection p q.1 q.2) := by
  apply contDiff_pi.2
  intro d
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d).comp
    (nativeDiscMidpointRawDirection p)
  let R := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) d
  exact contDiff_mulVec_three.comp ((R.contDiff.comp contDiff_fst).prodMk
    (L.contDiff.comp contDiff_snd))

/-- Native simultaneous rotation from the fixed centre. -/
def nativeDiscMidpointRotationTangent (p : Pt) (R : D → SO₃) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (TiltedTorus.productRotation R p) :=
  (tangentSpaceCastModel Iₛ p).symm.trans
    ((TiltedTorus.productRotation R).mfderivToContinuousLinearEquiv (by simp) p)

theorem nativeDiscMidpointRotationTangent_apply (p : Pt) (R : D → SO₃) (v : Fibre) :
    nativeDiscMidpointRotationTangent p R v = mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) p
      ((tangentSpaceCastModel Iₛ p).symm v) := by
  rw [nativeDiscMidpointRotationTangent, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

theorem nativeDiscMidpointRotatedDirection_eq (p : Pt) (R : D → SO₃) (v : Fibre) :
    nativeDiscMidpointRotatedDirection p (fun d ↦ (R d : M₃)) v =
      dartRawTangent (TiltedTorus.productRotation R p) (nativeDiscMidpointRotationTangent p R v) := by
  funext d
  rw [nativeDiscMidpointRotationTangent_apply]
  change (R d : M₃) *ᵥ dartRawTangent p ((tangentSpaceCastModel Iₛ p).symm v) d = _
  exact (dartRawTangent_productRotation R p ((tangentSpaceCastModel Iₛ p).symm v) d).symm

/-- The literal retained fibre formula as a function of one constant
midpoint, independent of gluing scale and attachment coordinate. -/
def nativeDiscSpatialAmbient (p : Pt) (z : Features × Fibre) : D → Vec3 :=
  mixedStageAmbientTube G φ axes z.1.1 z.1.2.1
    (nativeDiscMidpointRotatedDirection p z.1.2.2 z.2)

theorem contDiff_nativeDiscSpatialAmbient (p : Pt) :
    ContDiff ℝ ∞ (nativeDiscSpatialAmbient G φ axes p) := by
  have hpair : ContDiff ℝ ∞ (fun z : Features × Fibre ↦ (z.1.2.2, z.2)) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun z : Features × Fibre ↦
      nativeDiscMidpointRotatedDirection p z.1.2.2 z.2) :=
    (contDiff_nativeDiscMidpointRotatedDirection p).comp hpair
  exact (contDiff_mixedStageAmbientTube G φ axes).comp
    ((show ContDiff ℝ ∞ (fun z : Features × Fibre ↦ z.1.1) by fun_prop).prodMk
      ((show ContDiff ℝ ∞ (fun z : Features × Fibre ↦ z.1.2.1) by fun_prop).prodMk hv))

variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

theorem nativeDiscSpatialAmbient_actual :
    nativeDiscSpatialAmbient G φ axes (u.straightened axes o) =
      mixedStageCompatibleCoreSpatialAmbient G φ axes u := by
  have hDirection (R : Rot) (v : Fibre) :
      nativeDiscMidpointRotatedDirection (u.straightened axes o) R v =
        mixedStageCompatibleCoreSpatialDirection G axes u R v := by
    funext d
    unfold nativeDiscMidpointRotatedDirection mixedStageCompatibleCoreSpatialDirection
      nativeDiscMidpointRawDirection fixedRawDirection
    rfl
  funext z
  unfold nativeDiscSpatialAmbient mixedStageCompatibleCoreSpatialAmbient
  rw [hDirection]

/-- Every exact transport state is in the fixed-midpoint compact family;
its time, centre and physical rotation matrix are unchanged. -/
theorem nativeDiscMidpointFeatures_actual (T : StripProductTransport (u.straightened axes))
    (q : Square) :
    nativeDiscMidpointFeatures (u.straightened axes o) (q.2, T.rotations q) =
      mixedStageCompatibleCoreSpatialFeatures G axes u T q := by
  have h := nativeDiscMidpointFeatures_centre
    (u.straightened axes o) (q.2, T.rotations q)
  rw [T.rotation_base_eq q] at h
  exact Prod.ext rfl (Prod.ext h rfl)

/-- The native ambient finite-feature tube depends on the core strip only
at the prescribed midpoint, not through its nonuniform first source jets. -/
theorem nativeDiscSpatialAmbient_eq_of_midpoint {w : MixedStageCompatibleCoreMap G stage}
    (h : u.straightened axes o = w.straightened axes o) :
    mixedStageCompatibleCoreSpatialAmbient G φ axes u =
      mixedStageCompatibleCoreSpatialAmbient G φ axes w := by
  rw [← nativeDiscSpatialAmbient_actual G φ axes u,
    ← nativeDiscSpatialAmbient_actual G φ axes w, h]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscSpatialAmbient_eq_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscSpatialAmbient_eq_of_midpoint

end JainFirst.Unconditional.DiscNonlinear
