module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube

/-! The literal vertical derivative of the graph polygon tube at zero
uses a single symplectic form and genuine graph brane trace planes. -/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 Floer

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ω" => sphereProductForm D

/-- The reference form in the single product rotation model. -/
def modelSymplecticForm (u : ℂ → P) : SymplecticForm Fibre :=
  ((sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt (u 0)).transport
    (tangentSpaceCastModel Iₛ (u 0)).toLinearEquiv

theorem rotationTangent_eval₂ (w : ℂ) (v k : Fibre) :
    (Ω).eval₂ (A.rotatedCentre w)
      (graphPolygonRotationTangent (u 0) (A.transport.rotation w) v)
      (graphPolygonRotationTangent (u 0) (A.transport.rotation w) k) =
      modelSymplecticForm u v k := by
  rw [modelSymplecticForm,SymplecticForm.transport_apply,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    graphPolygonRotationTangent_apply,graphPolygonRotationTangent_apply]
  exact productRotation_eval₂ (A.transport.rotation w) (u 0) _ _

theorem verticalZero_eq_rotationTangent (w : ℂ) (v : Fibre)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w,0)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ A.tube G φ labels (w,a)) 0) :
    (show Fibre from e v) = graphPolygonRotationTangent (u 0) (A.transport.rotation w) v := by
  let x := TiltedTorus.productRotation (A.transport.rotation w) (u 0)
  have hx : A.tube G φ labels (w,0) = x :=
    graphPolygonRotatedTube_zero G φ labels (u 0) (A.parameters w)
  let I (y : P) := mfderiv Iₛ 𝓘(ℝ,Raw) (sphereProductInclusion D) y
  have hEq : fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) (A.features w,0) =
      (I (A.tube G φ labels (w,0))).comp e.toContinuousLinearMap := by
    rw [he]
    exact graphPolygonAmbientVertical_eq_native G φ labels (u 0) (A.parameters w) 0
  apply dartRawTangent_inj x
  funext j
  have ha := congrArg (fun y : Raw ↦ WithLp.ofLp (y j)) (DFunLike.congr_fun hEq v).symm
  change WithLp.ofLp ((I (A.tube G φ labels (w,0)) (e v)) j) =
    WithLp.ofLp (fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0))
      (graphPolygonRotationParameters (A.parameters w),0) v j) at ha
  rw [sphereProductInclusion_mfderiv_apply,
    graphPolygonTransportAmbient_fiberDerivative_zero G φ labels (u 0) (A.parameters w) v j] at ha
  have ha' : dartRawTangent (A.tube G φ labels (w,0)) (show Fibre from e v) j =
      dartRawTangent x (graphPolygonRotationTangent (u 0) (A.transport.rotation w) v) j := ha
  exact (congrArg (fun y : P ↦ dartRawTangent y (show Fibre from e v) j) hx).symm.trans ha'

/-- The true zero-displacement frame pulls the sphere form to the same
constant symplectic form at every point of the original closed surface. -/
theorem verticalZero_eval₂ (w : ℂ) (v k : Fibre)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w,0)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ A.tube G φ labels (w,a)) 0) :
    (Ω).eval₂ (A.tube G φ labels (w,0)) (e v) (e k) = modelSymplecticForm u v k := by
  have hx : A.tube G φ labels (w,0) = A.rotatedCentre w :=
    graphPolygonRotatedTube_zero G φ labels (u 0) (A.parameters w)
  let f (x : P) (a b : Fibre) : ℝ := (Ω).eval₂ x a b
  let r := graphPolygonRotationTangent (u 0) (A.transport.rotation w)
  change f (A.tube G φ labels (w,0)) (e v) (e k) = _
  calc
    _ = f (A.tube G φ labels (w,0)) (r v) (r k) :=
      congrArg₂ (f (A.tube G φ labels (w,0)))
        (verticalZero_eq_rotationTangent G φ labels A w v e he)
        (verticalZero_eq_rotationTangent G φ labels A w k e he)
    _ = f (A.rotatedCentre w) (r v) (r k) := congrArg (fun x ↦ f x (r v) (r k)) hx
    _ = _ := rotationTangent_eval₂ A w v k

variable [Fintype V]
  (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))

/-- The native moving trace plane is Lagrangian for the same fixed form. -/
theorem planes_isLagrangian {i : Fin (n+1)} {w : ℂ} (hw : w ∈ d.side i) :
    (modelSymplecticForm u).IsLagrangian (planes G φ labels A hSide i w) := by
  let hL := (graphBranes_valid G φ (V2.decoration (labels i))).2.1
  let L := NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))
  let x := A.rotatedCentre w
  let e := graphPolygonRotationTangent (u 0) (A.transport.rotation w)
  let Q := planes G φ labels A hSide i w
  obtain ⟨b,hb⟩ := rotatedCentre_support G φ labels A hSide hw
  have hP (v : Fibre) (hv : v ∈ Q) : e v ∈ L.tangent b :=
    (tangentAt_iff_mem_tangent L hL.isEmbedding.injective b hb (e v)).1
      ((planes_mem G φ labels A hSide hw v).1 hv)
  have hIso : (modelSymplecticForm u).IsIsotropic Q := by
    apply SymplecticForm.isIsotropic_iff.2
    intro v hv k hk
    rw [← rotationTangent_eval₂ A w v k]
    have h0 := SymplecticForm.isIsotropic_iff.1
      (hL.isLagrangianMap b).isIsotropic (e v) (hP v hv) (e k) (hP k hk)
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h0
    change (Ω).eval₂ x (e v) (e k) = 0
    exact (congrArg (fun y : P ↦ (Ω).eval₂ y (show Fibre from e v) (show Fibre from e k)) hb).symm.trans h0
  apply hIso.isLagrangian_of_finrank
  rw [planes_finrank G φ labels A hSide hw]
  exact graphBranes_half_dimension G φ (V2.decoration (labels i))

end JainFirst.Floer.V4.GraphPolygonReferenceField
