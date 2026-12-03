module

public import JainFirst.Pairwise.TrineSpatialFrameChange
import all JainFirst.Pairwise.TrineSpatialCompactTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Exact boundary-plane preservation by the original trine tube frames. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map)) {δ : ℝ}

local notation "Plane" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)

/-- Every realization of the literal compact tube has exactly the original
brane tangent planes in its actual frame at every regional state. -/
theorem trineSpatialTube_frame_trace (hδ : 0 ≤ δ)
    (S : SpatialStripTube Iₛ (M := P) δ Plane)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (b : StripW1p δ Plane 4) (hb : b ∈ S.region) (side : Bool) (s : ℝ)
    (v : TangentSpace Iₛ (stripMap (S.map b) (s, if side then 1 else 0))) :
    S.frame b (s, if side then 1 else 0) v ∈ Plane side s ↔
      (trineArcBrane side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) v := by
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  let q : Square := (stripParameter w.1, chordParameter w.2)
  have hq : q = trineSpatialEdge side s := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  let K (x : Fibre) := S.tube (w, x)
  have hK (x : Fibre) : K x = trineSpatialCompactTube u.map T (q, x) := by
    change S.tube (w, x) = _
    rw [← S.compactTube_pullback, hTube]
  obtain ⟨read, hread, hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ Plane
  have hEq : S.core ⊆ {b | S.value b = read b} := by
    intro c hc
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hc
    apply ZeroAtInftyContinuousMap.ext
    intro w
    exact (S.value_smooth ξ c hξ hjet w).trans (hread ξ c hξ hjet w).symm
  have hClosed : IsClosed {b | S.value b = read b} := isClosed_eq S.value.continuous read.continuous
  have hbEq : S.value b = read b := closure_minimal hEq hClosed (S.region_subset_closure_core hb)
  have ha : S.value b ⟨w, hw⟩ ∈ Plane side s := by
    rw [hbEq]
    exact hTrace b side s
  let x := S.value b ⟨w, hw⟩
  have hx : x ∈ ball (0 : Fibre) S.radius := S.value_ball hb _
  let e : Fibre ≃L[ℝ] TangentSpace Iₛ (K x) := (S.tube_frame w x hx).symm
  have he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ K x := by
    apply ContinuousLinearMap.ext
    intro a
    exact S.tube_frame_symm w x hx a
  have hSmooth : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ K (ball 0 S.radius) :=
    S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hz ↦ ⟨hw, hz⟩)
  have hSupport : ∀ a ∈ (Plane side s : Set Fibre) ∩ ball 0 S.radius,
      K a ∈ stripLabels globalTrine globalEquators side := by
    intro a ha
    rw [hK, hq]
    exact trineSpatialCompactTube_boundary u.map T (trineSpatialStripEdges u) side s a ha.1
  have hFibre := trineArcSpatialFiber_tangentAt side K (Plane side s) S.radius hSmooth hSupport
    (trineSpatialPlanes_finrank u.map T (trineSpatialStripEdges u) side s) ha hx e he (show Fibre from v)
  have hFrame : (S.frame b w : Fibre ≃L[ℝ] Fibre) = e.symm := S.frame_eq_tubeFrame hb hw
  have hVal : stripMap (S.map b) w = K x := S.stripMap_eq_tube hb hw
  exact (congrArg (fun E : Fibre ≃L[ℝ] Fibre ↦ E (show Fibre from v) ∈ Plane side s) hFrame).to_iff.trans
    (hFibre.trans (congrArg (fun p : P ↦ (trineArcBrane side).TangentAt p (show Fibre from v)) hVal.symm).to_iff)

variable {D' : StripData trineProductForm}
  {input' output' : HamiltonianChord D' globalTrine globalEquators}
  (v : Strip D' input' output') (T' : StripProductTransport (trineSpatialIndexedMap v.map))

/-- The actual smooth frame transition preserves both original moving
boundary planes at a common represented physical map. -/
theorem trineSpatialFrameChange_maps_planes (hδ : 0 ≤ δ)
    (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S' : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes v.map T' (trineSpatialStripEdges v)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hTube' : S'.compactTube = trineSpatialCompactTube v.map T')
    (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)
    (c : StripW1p δ (trineSpatialPlanes v.map T' (trineSpatialStripEdges v)) 4)
    (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)
    (hDomain' : ∀ z ∈ closedStrip,
      (trineSpatialResidualFeatureMap v.map T' z, S'.fullBoundedValue c z) ∈ trineSpatialResidualDomain v.map)
    (side : Bool) (s : ℝ) (a : Fibre) (ha : a ∈ trineSpatialPlanes u.map T (trineSpatialStripEdges u) side s) :
    trineSpatialFrameChange u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c)
        (s, if side then 1 else 0) a ∈ trineSpatialPlanes v.map T' (trineSpatialStripEdges v) side s := by
  let z : Point := (s, if side then 1 else 0)
  have hz : z ∈ closedStrip := by cases side <;> simp [z, closedStrip]
  rw [trineSpatialFrameChange_eq_frames u v T T' S S' hTube hTube' b c hb hc hMap hz (hDomain' z hz)]
  change S'.frame c z ((S.frame b z).symm a) ∈ trineSpatialPlanes v.map T' (trineSpatialStripEdges v) side s
  apply (trineSpatialTube_frame_trace v T' hδ S' hTube' c hc side s ((S.frame b z).symm a)).2
  rw [← hMap]
  apply (trineSpatialTube_frame_trace u T hδ S hTube b hb side s ((S.frame b z).symm a)).1
  change S.frame b z ((S.frame b z).symm a) ∈ trineSpatialPlanes u.map T (trineSpatialStripEdges u) side s
  rw [(S.frame b z).apply_symm_apply]
  exact ha

end JainFirst.Pairwise.TrineAmbient
