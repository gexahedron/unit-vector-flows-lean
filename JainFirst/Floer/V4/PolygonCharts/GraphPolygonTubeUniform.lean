module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonRotationTube
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.TiltedTorusRotations

/-! Compactness of the actual rotation parameters gives one uniform native
fibre radius, including the unbounded polygon collars. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem compactSpace_roundRotations : CompactSpace SO₃ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  exact ⟨by simpa only [image_univ, e.surjective.range_eq] using
    isCompact_univ.image e.continuous⟩

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Weights" => (ι → ℝ)
local notation "Q" => ((ι → Set.Icc (0 : ℝ) 1) × (D → SO₃))

/-- Closed bounded side weights and actual simultaneous rotations parameterize
a compact family without imposing any compactness of the punctured surface. -/
def graphPolygonRotationParameters : C(Q, Weights × Rot) :=
  ⟨fun q ↦ ((fun i ↦ (q.1 i : ℝ)), fun d ↦ (q.2 d : M₃)),
    (continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun d ↦ continuous_subtype_val.comp ((continuous_apply d).comp continuous_snd))⟩

/-- The actual fibre around the rotated centre. -/
def graphPolygonRotatedTube (x : P) (q : Q) (v : Fibre) : P :=
  graphPolygonFibreTube G φ labels (fun i ↦ (q.1 i : ℝ))
    (TiltedTorus.productRotation q.2 x) (graphPolygonRotationTangent x q.2 v)

theorem graphPolygonRotatedTube_zero (x : P) (q : Q) :
    graphPolygonRotatedTube G φ labels x q 0 = TiltedTorus.productRotation q.2 x := by
  rw [graphPolygonRotatedTube, map_zero]
  exact graphPolygonFibreTube_zero G φ labels _ _

theorem graphPolygonTransportAmbient_eq_rotatedTube (x : P) (q : Q) :
    (fun v ↦ graphPolygonTransportAmbient G φ labels x (graphPolygonRotationParameters q, v)) =
      sphereProductInclusion D ∘ graphPolygonRotatedTube G φ labels x q := by
  funext v d
  change graphPolygonAmbientTube G φ labels (fun i ↦ (q.1 i : ℝ))
    (graphPolygonRotatedCentre x (fun j ↦ (q.2 j : M₃)))
    (graphPolygonRotatedDirection x (fun j ↦ (q.2 j : M₃)) v) d = _
  rw [graphPolygonRotatedCentre_eq, graphPolygonRotatedDirection_eq]
  exact graphPolygonAmbientTube_eq_fibreTube G φ labels _ _ _ _

theorem contMDiff_graphPolygonRotatedTube (x : P) (q : Q) :
    ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (graphPolygonRotatedTube G φ labels x q) := by
  have hd : ContDiff ℝ ∞ (fun v : Fibre ↦
      graphPolygonRotatedDirection x (fun j ↦ (q.2 j : M₃)) v) :=
    (contDiff_graphPolygonRotatedDirection x).comp (contDiff_const.prodMk contDiff_id)
  have h := (contMDiff_graphPolygonRawTube G φ labels).comp
    ((contMDiff_const (c := fun i ↦ (q.1 i : ℝ))).prodMk
      ((contMDiff_const (c := TiltedTorus.productRotation q.2 x)).prodMk hd.contMDiff))
  refine h.congr ?_
  intro v
  rw [Function.comp_apply, graphPolygonRotatedDirection_eq]
  rfl

/-- The first derivative of the actual ambient finite-feature formula is
the rotated tangent in physical sphere coordinates. -/
theorem graphPolygonTransportAmbient_fiberDerivative_zero (x : P) (q : Q) (v : Fibre) (d : D) :
    ofLp (fiberDerivative (graphPolygonTransportAmbient G φ labels x)
      (graphPolygonRotationParameters q, 0) v d) =
      dartRawTangent (TiltedTorus.productRotation q.2 x) (graphPolygonRotationTangent x q.2 v) d := by
  let F := graphPolygonTransportAmbient G φ labels x
  let p := graphPolygonRotationParameters q
  let A := fiberDerivative F (p, (0 : Fibre))
  let C : (D → Vec3) →L[ℝ] R³ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hv : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hA : HasFDerivAt (fun a : Fibre ↦ F (p, a)) A ((fun s : ℝ ↦ s • v) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative F
      (p := (p, (0 : Fibre))) ((contDiff_graphPolygonTransportAmbient G φ labels x).differentiable (by simp) _)
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 (hA.comp_hasDerivAt 0 hv)
  have hTube := hasDerivAt_graphPolygonFibreTube_zero G φ labels (fun i ↦ (q.1 i : ℝ))
    (TiltedTorus.productRotation q.2 x) (graphPolygonRotationTangent x q.2 v) d
  have he : C ∘ (fun s : ℝ ↦ F (p, s • v)) =
      (fun s : ℝ ↦ ofLp (graphPolygonFibreTube G φ labels (fun i ↦ (q.1 i : ℝ))
        (TiltedTorus.productRotation q.2 x) (s • graphPolygonRotationTangent x q.2 v) d : Vec3)) := by
    funext s
    have ht := congrFun (congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) (s • v)) d
    change F (p, s • v) d = (graphPolygonRotatedTube G φ labels x q (s • v) d : Vec3) at ht
    change ofLp (F (p, s • v) d) = _
    rw [ht, graphPolygonRotatedTube, map_smul]
  change HasDerivAt (C ∘ fun s : ℝ ↦ F (p, s • v)) (C (A v)) 0 at hRaw
  rw [he] at hRaw
  exact hRaw.deriv.symm.trans hTube.deriv

private theorem dartRawTangent_inj (x : P) : Injective (dartRawTangent x) := by
  intro a b hab
  funext d
  let M := mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) (x d)
  have h : ofLp (M (a d)) = ofLp (M (b d)) := congrFun hab d
  have he : M (a d) = M (b d) := ofLp_injective (p := 2) h
  have hz : M (a d - b d) = 0 := by rw [map_sub, he, sub_self]
  have hn := norm_mvfderiv_unitSphere_coe (x d) (a d - b d)
  change ‖M (a d - b d)‖ = _ at hn
  rw [hz, norm_zero] at hn
  exact sub_eq_zero.mp ((tangentSpaceCastModel (𝓡 2) (x d)).injective
    ((norm_eq_zero.mp hn.symm).trans (map_zero _).symm))

/-- Uniform actual fibre injectivity, exact inverse vertical differential
and both native model norm bounds. -/
theorem exists_graphPolygonRotatedTube_radius (x : P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ q : Q, InjOn (graphPolygonRotatedTube G φ labels x q) (ball 0 r)) ∧
      ∃ e : ∀ (q : Q) (v : Fibre), v ∈ ball (0 : Fibre) r →
          Fibre ≃L[ℝ] TangentSpace Iₛ (graphPolygonRotatedTube G φ labels x q v),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (graphPolygonRotatedTube G φ labels x q) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iₛ (graphPolygonRotatedTube G φ labels x q v) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (graphPolygonRotatedTube G φ labels x q v) (e q v hv w)‖ := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  refine exists_compact_roundProduct_fiberChart graphPolygonRotationParameters
    (graphPolygonTransportAmbient G φ labels x) (contDiff_graphPolygonTransportAmbient G φ labels x)
    (fun b ↦ graphPolygonRotatedTube G φ labels x b.1 b.2) (contMDiff_graphPolygonRotatedTube G φ labels x)
    (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x) ?_
  intro q a b hab
  apply (graphPolygonRotationTangent x q.2).injective
  apply dartRawTangent_inj (TiltedTorus.productRotation q.2 x)
  funext d
  have h := congrArg (fun y : D → Vec3 ↦ ofLp (y d)) hab
  exact (graphPolygonTransportAmbient_fiberDerivative_zero G φ labels x q a d).symm.trans
    (h.trans (graphPolygonTransportAmbient_fiberDerivative_zero G φ labels x q b d))

end JainFirst.Floer.V4
