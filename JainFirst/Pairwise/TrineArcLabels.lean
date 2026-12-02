module

public import JainFirst.Pairwise.TrineLabelManifolds
public import JainFirst.Pairwise.TrineArcFibre
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Compact labels and their tangent frames for the native arcs

The literal trine and equator supports carry the common atlases of
`TrineLabelManifolds`. A chart taking a coordinate plane into one of these
labels reads its actual embedded tangent plane along that plane.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual native lower trine and upper equator branes, in strip order. -/
@[expose] def trineArcBrane (side : Bool) : BraneData I₃ TrineProduct where
  modelSpace := Fin 3 → ℝ
  chartSpace := Fin 3 → ℝ
  model := 𝓘(ℝ, Fin 3 → ℝ)
  carrier := nativeTwoLabels globalTrine globalEquators (finTwoEquiv.symm side)
  charts := trineLabelCharts (finTwoEquiv.symm side)
  embedding := Subtype.val

@[simp] theorem trineArcBrane_support (side : Bool) :
    (trineArcBrane side).support = stripLabels globalTrine globalEquators side := by
  change range (Subtype.val :
    nativeTwoLabels globalTrine globalEquators (finTwoEquiv.symm side) → TrineProduct) = _
  rw [Subtype.range_coe, nativeTwoLabels, Function.comp_apply, Equiv.apply_symm_apply]

theorem trineArcBrane_isManifold (side : Bool) :
    IsManifold (trineArcBrane side).model ∞ (trineArcBrane side).carrier :=
  trineLabel_isManifold (finTwoEquiv.symm side)

theorem trineArcBrane_boundaryless (side : Bool) : (trineArcBrane side).model.Boundaryless :=
  inferInstanceAs (𝓘(ℝ, Fin 3 → ℝ).Boundaryless)

theorem trineArcBrane_isSmoothEmbedding (side : Bool) :
    IsSmoothEmbedding (trineArcBrane side).model I₃ ∞ (trineArcBrane side).embedding :=
  trineLabel_isSmoothEmbedding (finTwoEquiv.symm side)

theorem trineArcBrane_isCompact (side : Bool) : IsCompact (trineArcBrane side).support := by
  rw [trineArcBrane_support]
  cases side
  · exact isCompact_globalTrine
  · exact isCompact_globalEquators

theorem trineArcBrane_compactSpace (side : Bool) : CompactSpace (trineArcBrane side).carrier := by
  apply isCompact_iff_compactSpace.mp
  simpa only [trineArcBrane, BraneData.support, Subtype.range_coe] using
    trineArcBrane_isCompact side

theorem trineArcBrane_finrank (side : Bool) :
    Module.finrank ℝ (trineArcBrane side).modelSpace = 3 := by
  change Module.finrank ℝ (Fin 3 → ℝ) = 3
  simp

/-- Each coordinate boundary plane has the dimension of the corresponding brane. -/
theorem trineArcPlanes_finrank (side : Bool) (s : ℝ) :
    Module.finrank ℝ (trineArcPlanes side s) = 3 := by
  let L : TrineArcFibre →ₗ[ℝ] ℝ × (ℝ × ℝ) :=
    (pL.prod (if side then aL.prod cL else bL.prod dL)).toLinearMap.comp
      trineArcCoordinates.toLinearMap
  have hker : L.ker = trineArcPlanes side s := LinearMap.ker_comp _ _
  have hsurj : Surjective L := by
    rintro ⟨p, x, y⟩
    cases side
    · exact ⟨trineArcCoordinates.symm ((0, p), ((0, x), (0, y))), by simp [L, pL, bL, dL]⟩
    · exact ⟨trineArcCoordinates.symm ((0, p), ((x, 0), (y, 0))), by simp [L, pL, aL, cL]⟩
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective L hsurj, finrank_top, hker] at h
  norm_num [TrineArcFibre, Module.finrank_prod] at h
  omega

/-- The forward chart frame identifies the actual brane tangent with the coordinate
plane at every point of the charted label. -/
theorem trineArcChart_frame_mem_tangentAt {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (side : Bool) (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, W) TrineProduct W ∞)
    (P : Submodule ℝ W)
    (hP : ψ.toOpenPartialHomeomorph.IsImage (stripLabels globalTrine globalEquators side) P)
    {x : TrineProduct} (hx : x ∈ ψ.source) (hplane : ψ x ∈ P) (v : TangentSpace I₃ x) :
    partialChartFrame ψ x hx v ∈ P ↔ (trineArcBrane side).TangentAt x v := by
  let B := trineArcBrane side
  let : B.model.Boundaryless := trineArcBrane_boundaryless side
  have hB := trineArcBrane_isSmoothEmbedding side
  have hP' : ψ.toOpenPartialHomeomorph.IsImage B.support P := by
    simpa only [B, trineArcBrane_support] using hP
  obtain ⟨a, rfl⟩ : x ∈ B.support := (hP' hx).mp hplane
  rw [tangentAt_iff_mem_tangent B hB.isEmbedding.injective a rfl v]
  rw [← adaptedChart_frame_tangent hB hx hP']
  let e := partialChartFrame ψ (B.embedding a) hx
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ e.injective hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- The same frame test expressed at a point of the parametrizing plane. -/
theorem trineArcChart_symm_frame_mem_tangentAt {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (side : Bool) (χ : PartialDiffeomorph 𝓘(ℝ, W) I₃ W TrineProduct ∞)
    (P : Submodule ℝ W)
    (hP : χ.toOpenPartialHomeomorph.IsImage P (stripLabels globalTrine globalEquators side))
    {q : W} (hq : q ∈ χ.source) (hplane : q ∈ P) (v : TangentSpace I₃ (χ q)) :
    partialChartFrame χ.symm (χ q) (χ.map_source hq) v ∈ P ↔
      (trineArcBrane side).TangentAt (χ q) v :=
  trineArcChart_frame_mem_tangentAt side χ.symm P hP.symm (χ.map_source hq)
    ((χ.toPartialEquiv.left_inv hq).symm ▸ hplane) v

/-- A fibre chart mapping a three-dimensional plane ball into the literal label
has exactly the actual brane tangent as its plane derivative. -/
theorem trineArcSpatialFiber_tangentAt
    (side : Bool) (f : TrineArcFibre → TrineProduct) (Q : Submodule ℝ TrineArcFibre) (r : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ, TrineArcFibre) I₃ ∞ f (ball 0 r))
    (himage : ∀ q ∈ (Q : Set TrineArcFibre) ∩ ball 0 r,
      f q ∈ stripLabels globalTrine globalEquators side)
    (hdim : Module.finrank ℝ Q = 3) {q : TrineArcFibre} (hq : q ∈ Q) (hr : q ∈ ball 0 r)
    (e : TrineArcFibre ≃L[ℝ] TangentSpace I₃ (f q))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, TrineArcFibre) I₃ f q)
    (v : TangentSpace I₃ (f q)) :
    e.symm v ∈ Q ↔ (trineArcBrane side).TangentAt (f q) v := by
  let B := trineArcBrane side
  let : B.model.Boundaryless := trineArcBrane_boundaryless side
  let : IsManifold B.model ∞ B.carrier := trineArcBrane_isManifold side
  exact spatialFiberBoundary_tangentAt B (trineArcBrane_isSmoothEmbedding side) f Q r hf
    (by simpa only [B, trineArcBrane_support] using himage)
    (hdim.trans (trineArcBrane_finrank side).symm) hq hr e he v

end JainFirst.Pairwise.TrineAmbient
