module

public import JainFirst.Pairwise.TrineSpatialNativeTranslationField
public import JainFirst.Pairwise.TrineSpatialCompactTubeCentralFrame
public import JainFirst.Floer.V4.PairExistence.StripLongitudinalTangents
import all JainFirst.Floer.Strip

/-! The genuine longitudinal field satisfies both actual curved trine
trace conditions in every realization of the same original tube. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "ξ" => trineSpatialNativeTranslationField u T
local notation "phys" => stripMap u.map

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Differentiating the original two boundary curves gives the native
trace-plane membership of the actual longitudinal field. -/
theorem trineSpatialNativeTranslationField_mem_planes
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T) :
    ∀ s : ℝ, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
  have hSide (side : Bool) (s : ℝ) : ξ (s, if side then 1 else 0) ∈ planes side s := by
    let t : ℝ := if side then 1 else 0
    let z : Point := (s, t)
    have ht : t ∈ Icc (0 : ℝ) 1 := by cases side <;> norm_num [t]
    have hz : z ∈ closedStrip := ht
    have hq (r : ℝ) : (stripParameter r, chordParameter t) = trineSpatialEdge side r := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      cases side <;> norm_num [t, chordParameter, chordStart, chordFinish, trineSpatialEdge]
    have hRange (r : ℝ) : phys (r, t) ∈ (trineArcBrane side).support := by
      change u.map (stripParameter r, chordParameter t) ∈ _
      rw [hq r]
      exact trineSpatialStripEdges u side r
    let W : Fibre := mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0)
    have hT : (trineArcBrane side).TangentAt (phys z) W :=
      (trineArcBrane side).tangentAt_of_strip_longitudinal
        (trineArcBrane_isSmoothEmbedding side) u.smooth ht hRange s
    have hField : ξ z = (S.frame 0 z : Fibre ≃L[ℝ] Fibre) W :=
      trineSpatialNativeTranslationField_eq_mfderivWithin u T S hTube hz
    have hE : (trineSpatialCenterFrame u.map T (trineSpatialEdge side s) (ξ z) : Fibre) = W := by
      rw [← hq s, ← trineSpatialStripTube_frame_zero u T δ S hTube z hz,
        hField, ContinuousLinearEquiv.symm_apply_apply]
    apply (trineSpatialPlanes_mem u.map T (trineSpatialStripEdges u) side s (ξ z)).2
    rw [hE]
    have hpoint : phys z = u.map (trineSpatialEdge side s) := congrArg u.map (hq s)
    exact hpoint ▸ hT
  exact fun s ↦ ⟨hSide false s, hSide true s⟩

end JainFirst.Pairwise.TrineAmbient
