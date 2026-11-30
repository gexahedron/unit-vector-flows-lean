module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeCoordinates
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.TiltedTorusRotations

/-! Smooth finite-dimensional features and actual vertical tangents for the
graph polygon tube in simultaneous round rotation frames. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Weights" => (ι → ℝ)

/-- The polygon tube, expressed on the actual target and raw direction slots. -/
def graphPolygonRawTube (weights : Weights) (x : P) (v : Raw) : P :=
  graphAxisRotation (graphPolygonAxes G φ labels weights (fun d ↦ ofLp (x d : Vec3)) v) 1 x

/-- Smoothness in the physical sphere point and the finite coordinate slots. -/
theorem contMDiff_graphPolygonRawTube :
    ContMDiff ((𝓘(ℝ, Weights)).prod ((Iₛ).prod 𝓘(ℝ, Raw))) Iₛ ∞
      (fun z : Weights × (P × Raw) ↦ graphPolygonRawTube G φ labels z.1 z.2.1 z.2.2) := by
  let I' := (𝓘(ℝ, Weights)).prod ((Iₛ).prod 𝓘(ℝ, Raw))
  have hw : ContMDiff I' 𝓘(ℝ, Weights) ∞ (fun z : Weights × (P × Raw) ↦ z.1) := contMDiff_fst
  have hx : ContMDiff I' Iₛ ∞ (fun z : Weights × (P × Raw) ↦ z.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hr : ContMDiff I' 𝓘(ℝ, Raw) ∞
      (fun z : Weights × (P × Raw) ↦ fun d ↦ ofLp (z.2.1 d : Vec3)) :=
    contMDiff_pi_module_iff.2 fun d ↦ contMDiff_unitSphere_raw.comp (contMDiff_apply.comp hx)
  have hv : ContMDiff I' 𝓘(ℝ, Raw) ∞ (fun z : Weights × (P × Raw) ↦ z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hp : ContMDiff I' 𝓘(ℝ, Raw × Raw) ∞
      (fun z : Weights × (P × Raw) ↦ ((fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hr.prodMk hv
  have hq : ContMDiff I' 𝓘(ℝ, Weights × (Raw × Raw)) ∞
      (fun z : Weights × (P × Raw) ↦ (z.1, (fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hw.prodMk hp
  have hAxis := (contDiff_graphPolygonAxes G φ labels).contMDiff.comp hq
  exact contMDiff_graphAxisRotation_joint.comp
    ((hAxis.prodMk (contMDiff_const (c := (1 : ℝ)))).prodMk hx)

/-- Exact tangent transport out of the fixed model space at the centre. -/
def graphPolygonRotationTangent (x : P) (R : D → SO₃) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (TiltedTorus.productRotation R x) :=
  (tangentSpaceCastModel Iₛ x).symm.trans
    ((TiltedTorus.productRotation R).mfderivToContinuousLinearEquiv (by simp) x)

theorem graphPolygonRotationTangent_apply (x : P) (R : D → SO₃) (v : Fibre) :
    graphPolygonRotationTangent x R v = mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x
      ((tangentSpaceCastModel Iₛ x).symm v) := by
  rw [graphPolygonRotationTangent, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

/-- Read a fixed native model vector in the actual centre's ambient tangent. -/
def graphPolygonFixedRawDirection (x : P) : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun y : UnitSphere ↦ (y : Vec3)) (x d)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ (Fin 2)) d).comp
          (tangentSpaceCastModel Iₛ x).symm.toContinuousLinearMap))

/-- Raw centre for any matrices, with orthogonality imposed only on actual frames. -/
def graphPolygonRotatedCentre (x : P) (R : Rot) : Raw :=
  fun d ↦ R d *ᵥ ofLp (x d : Vec3)

theorem contDiff_graphPolygonRotatedCentre {k : ℕ∞ω} (x : P) :
    ContDiff ℝ k (graphPolygonRotatedCentre x) := by
  apply contDiff_pi.2
  intro d
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) d
  exact contDiff_mulVec_three.comp (L.contDiff.prodMk contDiff_const)

/-- Raw direction for any matrices, restricting to the physical tangent on actual frames. -/
def graphPolygonRotatedDirection (x : P) (R : Rot) (v : Fibre) : Raw :=
  fun d ↦ R d *ᵥ graphPolygonFixedRawDirection x v d

theorem contDiff_graphPolygonRotatedDirection {k : ℕ∞ω} (x : P) :
    ContDiff ℝ k (fun q : Rot × Fibre ↦ graphPolygonRotatedDirection x q.1 q.2) := by
  apply contDiff_pi.2
  intro d
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d).comp
    (graphPolygonFixedRawDirection x)
  let R := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) d
  exact contDiff_mulVec_three.comp ((R.contDiff.comp contDiff_fst).prodMk
    (L.contDiff.comp contDiff_snd))

/-- The rotated ambient point is exactly the actual rotated sphere point. -/
theorem graphPolygonRotatedCentre_eq (x : P) (R : D → SO₃) :
    graphPolygonRotatedCentre x (fun d ↦ (R d : M₃)) =
      fun d ↦ ofLp (TiltedTorus.productRotation R x d : Vec3) :=
  funext fun d ↦ (TiltedTorus.sphereRotation_coordinates (R d) (x d)).symm

/-- The rotated raw direction is exactly the inclusion derivative of the
rotated native tangent. -/
theorem graphPolygonRotatedDirection_eq (x : P) (R : D → SO₃) (v : Fibre) :
    graphPolygonRotatedDirection x (fun d ↦ (R d : M₃)) v =
      dartRawTangent (TiltedTorus.productRotation R x) (graphPolygonRotationTangent x R v) := by
  funext d
  rw [graphPolygonRotationTangent_apply]
  change (R d : M₃) *ᵥ dartRawTangent x ((tangentSpaceCastModel Iₛ x).symm v) d = _
  exact (dartRawTangent_productRotation R x ((tangentSpaceCastModel Iₛ x).symm v) d).symm

/-- Global ambient feature formula for the exact polygon fibre. -/
def graphPolygonTransportAmbient (x : P) (b : (Weights × Rot) × Fibre) : D → Vec3 :=
  graphPolygonAmbientTube G φ labels b.1.1 (graphPolygonRotatedCentre x b.1.2)
    (graphPolygonRotatedDirection x b.1.2 b.2)

theorem contDiff_graphPolygonTransportAmbient (x : P) :
    ContDiff ℝ ∞ (graphPolygonTransportAmbient G φ labels x) := by
  let B := (Weights × Rot) × Fibre
  have hR : ContDiff ℝ ∞ (fun b : B ↦ b.1.2) := by fun_prop
  have hw : ContDiff ℝ ∞ (fun b : B ↦ b.1.1) := by fun_prop
  have hv := (contDiff_graphPolygonRotatedDirection (k := ∞) x).comp
    (hR.prodMk (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : B → Fibre)))
  exact (contDiff_graphPolygonAmbientTube G φ labels).comp
    (hw.prodMk (((contDiff_graphPolygonRotatedCentre x).comp hR).prodMk hv))

end JainFirst.Floer.V4
