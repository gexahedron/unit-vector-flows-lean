module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.NativeInterface.V2.Application

/-! The reference polygon completion has the exact pulled-back labelled
brane planes. Its nonlinear fibre and every off-centre derivative
preserve the same boundary condition. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open JainFirst.NativeInterface.V2 Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" i => NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))

variable {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))

/-- The honest rotated centre used in the tube formula. -/
def rotatedCentre (w : ℂ) : P :=
  TiltedTorus.productRotation (A.transport.rotation w) (u 0)

include hSide in
/-- The rotated centre lies in the actual support of this label. -/
theorem rotatedCentre_support {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i) :
    A.rotatedCentre w ∈ (B i).support := by
  have hws : w ∈ d.surface := by
    have h : w ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨i, hw⟩
    rw [DiscBoundaryExpansion.originalSides_partition d] at h
    exact h.1
  rw [rotatedCentre, A.transport.rotation_base_eq w hws, graphBranes_support]
  exact hSide i hw

/-- Boundary planes of the literal native completion. -/
def planes (i : Fin (n + 1)) (w : ℂ) : Submodule ℝ Fibre := by
  classical
  exact if hw : w ∈ d.side i then
    branePlaneInFrame (B i) (A.rotatedCentre w) (rotatedCentre_support G φ labels A hSide hw)
      (graphPolygonRotationTangent (u 0) (A.transport.rotation w))
    else ⊥

theorem planes_mem {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i) (v : Fibre) :
    v ∈ planes G φ labels A hSide i w ↔
      (B i).TangentAt (A.rotatedCentre w)
        (graphPolygonRotationTangent (u 0) (A.transport.rotation w) v) := by
  rw [planes, dite_eq_left hw]
  exact branePlaneInFrame_mem _ _ _ _
    (graphBranes_valid G φ (V2.decoration (labels i))).2.1.isEmbedding.injective v

theorem planes_finrank {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i) :
    finrank ℝ (planes G φ labels A hSide i w) = finrank ℝ (B i).modelSpace := by
  have h := graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (B i).model ∞ (B i).carrier := h.1
  rw [planes, dite_eq_left hw]
  exact branePlaneInFrame_finrank _ _ _ _ h.2.1.isImmersion

/-- Off-shell displacements in the exact native trace plane have the
proper graph-brane boundary condition. -/
theorem tube_mem_side {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i)
    {v : Fibre} (hv : v ∈ planes G φ labels A hSide i w) :
    A.tube G φ labels (w, v) ∈ (B i).support := by
  rw [graphBranes_support]
  have hs := A.onSide i w hw
  have hcentre := rotatedCentre_support G φ labels A hSide hw
  rw [graphBranes_support] at hcentre
  exact graphPolygonFibreTube_mem_side G φ labels (A.weights w) i hs.1 hs.2 _ _
    hcentre ((planes_mem G φ labels A hSide hw v).1 hv)

/-- The actual inverse vertical frame reads the true embedded tangent at
every small boundary displacement. -/
theorem tube_frame_boundary {r : ℝ} {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i)
    {v : Fibre} (hv : v ∈ planes G φ labels A hSide i w) (hvr : v ∈ ball 0 r)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w, v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ A.tube G φ labels (w, a)) v) :
    ∀ a : TangentSpace Iₛ (A.tube G φ labels (w, v)),
      e.symm a ∈ planes G φ labels A hSide i w ↔
        (B i).TangentAt (A.tube G φ labels (w, v)) a := by
  have hB := graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (B i).model ∞ (B i).carrier := hB.1
  let : (B i).model.Boundaryless := by
    generalize V2.decoration (labels i) = k
    cases k <;> dsimp [NativeInterface.V2.graphBranes] <;> infer_instance
  exact spatialFiberBoundary_tangentAt (B i) hB.2.1.isSmoothEmbedding
    (fun a ↦ A.tube G φ labels (w, a)) (planes G φ labels A hSide i w) r
    (A.contMDiff_tube_fibre G φ labels w).contMDiffOn
    (fun _ ha ↦ tube_mem_side G φ labels A hSide hw ha.1)
    (planes_finrank G φ labels A hSide hw) hv hvr e he

end JainFirst.Floer.V4.GraphPolygonReferenceField
