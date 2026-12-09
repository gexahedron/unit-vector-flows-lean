module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Common exact native fibre radius over the simultaneous rotation
family of a single original disc-face midpoint. -/

public noncomputable section

open Function LieAlgebra.Orthogonal Manifold Matrix Metric NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Q" => (ChordInterval × (D → SO₃))

/-- The literal native tube over a fixed exact midpoint. -/
def nativeDiscMidpointFibre (p : Pt) (q : Q) (v : Fibre) : Pt :=
  mixedStageRawTube G φ axes q.1 (TiltedTorus.productRotation q.2 p)
    (nativeDiscMidpointRotatedDirection p (fun d ↦ (q.2 d : M₃)) v)

theorem contMDiff_nativeDiscMidpointFibre (p : Pt) (q : Q) :
    ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (nativeDiscMidpointFibre G φ axes p q) := by
  have hd : ContDiff ℝ ∞ (fun v : Fibre ↦
      nativeDiscMidpointRotatedDirection p (fun d ↦ (q.2 d : M₃)) v) :=
    (contDiff_nativeDiscMidpointRotatedDirection p).comp (contDiff_const.prodMk contDiff_id)
  exact (contMDiff_mixedStageRawTube G φ axes).comp
    ((contMDiff_const (c := (q.1 : ℝ))).prodMk
      ((contMDiff_const (c := TiltedTorus.productRotation q.2 p)).prodMk hd.contMDiff))

theorem nativeDiscSpatialAmbient_eq_midpointFibre (p : Pt) (q : Q) :
    (fun v : Fibre ↦ nativeDiscSpatialAmbient G φ axes p (nativeDiscMidpointFeatures p q, v)) =
      sphereProductInclusion D ∘ nativeDiscMidpointFibre G φ axes p q := by
  funext v d
  change mixedStageAmbientTube G φ axes q.1
    (nativeDiscMidpointFeatures p q).2.1 (nativeDiscMidpointRotatedDirection p
      (fun d ↦ (q.2 d : M₃)) v) d =
        (nativeDiscMidpointFibre G φ axes p q v d : Vec3)
  rw [nativeDiscMidpointFeatures_centre]
  exact mixedStageAmbientTube_eq_rawTube G φ axes _ _ _ _

theorem nativeDiscMidpointFibre_derivative_zero (p : Pt) (q : Q) (v : Fibre) (d : D) :
    ofLp (fiberDerivative (nativeDiscSpatialAmbient G φ axes p) (nativeDiscMidpointFeatures p q, 0) v d) =
      (exp ((q.1 : ℝ) • crossProductMatrix ℝ (ofLp (axes d)))) *ᵥ
        dartRawTangent (TiltedTorus.productRotation q.2 p)
          (nativeDiscMidpointRotationTangent p q.2 v) d := by
  let z := nativeDiscMidpointFeatures p q
  let A := fiberDerivative (nativeDiscSpatialAmbient G φ axes p) (z, (0 : Fibre))
  let C : (D → Vec3) →L[ℝ] R³ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hv : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hA : HasFDerivAt (fun a : Fibre ↦ nativeDiscSpatialAmbient G φ axes p (z, a)) A ((fun s : ℝ ↦ s • v) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative (nativeDiscSpatialAmbient G φ axes p)
      (p := (z, (0 : Fibre))) ((contDiff_nativeDiscSpatialAmbient G φ axes p).differentiable (by simp) _)
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 (hA.comp_hasDerivAt 0 hv)
  have hTube := hasDerivAt_mixedStageRawTube_direction_zero G φ axes (q.1 : ℝ)
    (TiltedTorus.productRotation q.2 p) (nativeDiscMidpointRotationTangent p q.2 v) d
  have he : C ∘ (fun s : ℝ ↦ nativeDiscSpatialAmbient G φ axes p (z, s • v)) =
      (fun s : ℝ ↦ ofLp (mixedStageRawTube G φ axes (q.1 : ℝ)
        (TiltedTorus.productRotation q.2 p)
        (s • dartRawTangent (TiltedTorus.productRotation q.2 p)
          (nativeDiscMidpointRotationTangent p q.2 v)) d : Vec3)) := by
    funext s
    have ht := congrFun (congrFun (nativeDiscSpatialAmbient_eq_midpointFibre G φ axes p q) (s • v)) d
    change nativeDiscSpatialAmbient G φ axes p (z, s • v) d = (nativeDiscMidpointFibre G φ axes p q (s • v) d : Vec3) at ht
    change ofLp (nativeDiscSpatialAmbient G φ axes p (z, s • v) d) = _
    let t := TiltedTorus.productRotation q.2 p
    let v' := nativeDiscMidpointRotationTangent p q.2 v
    have hs : dartRawTangent t (s • v') = s • dartRawTangent t v' := by
      funext e
      let L := mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) (t e)
      change ofLp (L (s • v' e)) = s • ofLp (L (v' e))
      rw [L.map_smul, ofLp_smul]
    rw [ht, nativeDiscMidpointFibre, nativeDiscMidpointRotatedDirection_eq, map_smul]
    exact congrArg (fun a : Raw ↦ ofLp (mixedStageRawTube G φ axes (q.1 : ℝ) t a d : Vec3)) hs
  change HasDerivAt (C ∘ fun s : ℝ ↦ nativeDiscSpatialAmbient G φ axes p (z, s • v)) (C (A v)) 0 at hRaw
  rw [he] at hRaw
  exact hRaw.deriv.symm.trans hTube.deriv

private theorem nativeDiscMidpointRawTangent_injective (p : Pt) :
    Injective (dartRawTangent p) := by
  intro a b hab
  funext d
  exact sphereRawTangent_injective' (p d) (congrFun hab d)

theorem nativeDiscMidpointFibre_derivative_zero_injective (p : Pt) (q : Q) :
    Injective (fiberDerivative (nativeDiscSpatialAmbient G φ axes p) (nativeDiscMidpointFeatures p q, 0)) := by
  intro v w h
  apply (nativeDiscMidpointRotationTangent p q.2).injective
  apply nativeDiscMidpointRawTangent_injective (TiltedTorus.productRotation q.2 p)
  funext d
  let R := sphereHeightRotation (axes d) (q.1 : ℝ)
  have hR : (R : M₃) =
      exp ((q.1 : ℝ) • crossProductMatrix ℝ (ofLp (axes d))) := by
    change exp ((q.1 : ℝ) • (soThreeEquiv ℝ (ofLp (axes d)) : M₃)) = _
    rw [coe_soThreeEquiv]
  have hd := congrArg (fun y : D → Vec3 ↦ ofLp (y d)) h
  rw [nativeDiscMidpointFibre_derivative_zero G φ axes p q v d,
    nativeDiscMidpointFibre_derivative_zero G φ axes p q w d, ← hR] at hd
  have hInv (x : R³) : ((R⁻¹ : SO₃) : M₃) *ᵥ ((R : M₃) *ᵥ x) = x := by
    simpa only [inv_inv] using graphRotation_mulVec_inv_mulVec R⁻¹ x
  have hh := congrArg (fun b ↦ ((R⁻¹ : SO₃) : M₃) *ᵥ b) hd
  rw [hInv, hInv] at hh
  exact hh

/-- One actual fibre radius and one two-sided frame comparison for every
native time and rotation from the fixed midpoint. No derivative of a face
profile and no Sobolev norm-equivalence constant enter the bound. -/
theorem exists_nativeDiscMidpointFibre_radius (p : Pt) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ q : Q, InjOn (nativeDiscMidpointFibre G φ axes p q) (ball 0 r)) ∧
      ∃ e : ∀ (q : Q) v, v ∈ ball (0 : Fibre) r →
          Fibre ≃L[ℝ] TangentSpace Iₛ (nativeDiscMidpointFibre G φ axes p q v),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (nativeDiscMidpointFibre G φ axes p q) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iₛ (nativeDiscMidpointFibre G φ axes p q v) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (nativeDiscMidpointFibre G φ axes p q v) (e q v hv w)‖ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let : CompactSpace SO₃ := ⟨by
    let H := stiefelTwoHomeomorphSpecialOrthogonalGroup
    simpa only [image_univ, H.surjective.range_eq] using isCompact_univ.image H.continuous⟩
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.1 isCompact_Icc
  exact exists_compact_roundProduct_fiberChart (nativeDiscMidpointFeatures p) (nativeDiscSpatialAmbient G φ axes p)
    (contDiff_nativeDiscSpatialAmbient G φ axes p)
    (fun qv ↦ nativeDiscMidpointFibre G φ axes p qv.1 qv.2)
    (contMDiff_nativeDiscMidpointFibre G φ axes p)
    (nativeDiscSpatialAmbient_eq_midpointFibre G φ axes p)
    (nativeDiscMidpointFibre_derivative_zero_injective G φ axes p)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscMidpointFibre_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscMidpointFibre_radius

end JainFirst.Unconditional.DiscNonlinear
