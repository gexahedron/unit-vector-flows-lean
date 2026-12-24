module

public import JainFirst.Pairwise.TrineSpatialOffCenterFrameMaps
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Intertwining the two literal geometric jet symbols at the selected relative strip. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Coefficients

variable {D₀ : StripData trineProductForm}
  {input₀ output₀ : HamiltonianChord D₀ globalTrine globalEquators}
  (v : Strip D₀ input₀ output₀)
  (T : StripProductTransport (trineSpatialIndexedMap v.map)) {δ : ℝ}
  (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes v.map T (trineSpatialStripEdges v)))
  (B : StripData trineProductForm)

local notation "g" => trineSpatialResidualPrincipal v.map B
local notation "f" => trineSpatialResidualZeroth v.map B
local notation "dom" => trineSpatialResidualDomain v.map
local notation "χ" => trineSpatialResidualFeatureMap v.map T

theorem trineSpatial_coefficientFirstJet_eq_shiftedPair
    (hTube : S.compactTube = trineSpatialCompactTube v.map T)
    (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip)
    (hx : ξ z ∈ ball 0 S.radius) (hd : (χ z, ξ z) ∈ dom) (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet g f (trineSpatialResidualJetAt v.map T z) (ξ z)
        (fderivWithin ℝ ξ closedStrip z (0, 1)) j = S.shiftedPairFirstJet B ξ z j := by
  let q := trineSpatialResidualJetAt v.map T z
  let U := trineSpatialResidualPrimary ⁻¹' dom
  have hU : IsOpen U := (isOpen_trineSpatialResidualDomain v.map).preimage
    (contDiff_trineSpatialResidualPrimary (n := ∞)).continuous
  have hq : (q, ξ z) ∈ U := hd
  have hG := (((contDiffOn_trineSpatialResidualPrincipal v.map B) _ hq).contDiffAt
      (hU.mem_nhds hq)).differentiableAt (by simp)
  have hF₀ := (((contDiffOn_trineSpatialResidualZeroth v.map B) _ hq).contDiffAt
      (hU.mem_nhds hq)).differentiableAt (by simp)
  have hag : DifferentiableAt ℝ (fun x : Fibre ↦ (q, x)) (ξ z) :=
    ((hasFDerivAt_const q (ξ z)).prodMk (hasFDerivAt_id (ξ z))).differentiableAt
  have hF : DifferentiableAt ℝ (fun x : Fibre ↦ f (q, x)) (ξ z) := hF₀.comp (ξ z) hag
  have hNear : ∀ᶠ x : Fibre in 𝓝 (ξ z), (χ z, x) ∈ dom :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((isOpen_trineSpatialResidualDomain v.map).mem_nhds hd)
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hPG : (fun x : Fibre ↦ g (q, x)) =ᶠ[𝓝 (ξ z)] S.pairPrincipalInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact trineSpatialResidualPrincipal_eq_otherPair v T S hTube B z hzC x hxb hxd
  have hPF : (fun x : Fibre ↦ f (q, x)) =ᶠ[𝓝 (ξ z)] S.pairZerothResidualInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact trineSpatialResidualZeroth_eq_otherPair v T S hTube B z hz x hxb hxd
  exact S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet B ξ z g f q hG hF hPG hPF j

end Coefficients

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {δ : ℝ} (r : TrineSpatialOffCenterRegularity u δ)

local notation "ξ" => r.tube.fullBoundedValue r.coordinate

variable (T' : StripProductTransport (trineSpatialIndexedMap u.map))
  (S' : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T' (trineSpatialStripEdges u)))

local notation "η" => S'.fullBoundedValue 0
local notation "F" => trineSpatialFrameChange r.reference u r.transport T' ξ η

/-- The actual old off-center and new centered geometric symbols intertwine
on every open-strip point and all three independent raw variation slots. -/
theorem TrineSpatialOffCenterRegularity.frameChange_geometricJet
    (hTube' : S'.compactTube = trineSpatialCompactTube u.map T')
    (hMap' : S'.map 0 = u.map)
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ w ∈ closedStrip, background' w = trineSpatialResidualJetAt u.map T' w)
    {z : Point} (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet
        (trineSpatialResidualPrincipal u.map D)
        (trineSpatialResidualZeroth u.map D)
        (background' z) 0 0 (stripFibreJetField F z j) =
      F z (spatialCoefficientFirstJet
        (trineSpatialResidualPrincipal r.reference.map D)
        (trineSpatialResidualZeroth r.reference.map D)
        (r.background z) (ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) j) := by
  let S₀ := r.tube
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  obtain ⟨hDom, hDom', ⟨hSmooth, _, _⟩, _⟩ :=
    TrineSpatialOffCenterRegularity.frameChange_memLp r T' S' background' hJet'
  have hR := S₀.core_subset_region r.coordinate_core
  have hR' := S'.zero_mem_region
  have hξ := contDiffOn_trineSpatial_fullBoundedValue r.reference
    r.transport S₀ r.coordinate r.coordinate_core
  have hη0 : η = 0 := map_zero _
  have hη : ContDiffOn ℝ ∞ η closedStrip := by rw [hη0]; exact contDiff_const.contDiffOn
  have hBall (w : Point) (_ : w ∈ closedStrip) : ξ w ∈ ball 0 S₀.radius := by
    rw [S₀.fullBoundedValue_apply]
    exact S₀.value_ball hR _
  have hBall' (w : Point) (_ : w ∈ closedStrip) : η w ∈ ball 0 S'.radius := by
    rw [S'.fullBoundedValue_apply]
    exact S'.value_ball hR' _
  have hMap := r.actual_map.trans hMap'.symm
  have hPhysical (w : Point) (hw : w ∈ closedStrip) : S₀.tube (w, ξ w) = S'.tube (w, η w) := by
    rw [← S₀.stripMap_eq_tube_fullBoundedValue hR hw, ← S'.stripMap_eq_tube_fullBoundedValue hR' hw, hMap]
  have hFrames (w : Point) (hw : w ∈ closedStrip) :
      F w = (S'.tube_frame w (η w) (hBall' w hw) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
        (S₀.tube_frame w (ξ w) (hBall w hw) : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
    let compose (L R : Fibre ≃L[ℝ] Fibre) := L.toContinuousLinearMap.comp R.symm.toContinuousLinearMap
    have h : F w = compose (S'.frame 0 w) (S₀.frame r.coordinate w) :=
      trineSpatialFrameChange_eq_frames r.reference u r.transport T' S₀ S'
        r.tube_literal hTube' r.coordinate 0 hR hR' hMap hw (hDom' w hw)
    rw [S₀.frame_eq_tubeFrame_fullBoundedValue hR hw (hBall w hw),
      S'.frame_eq_tubeFrame_fullBoundedValue hR' hw (hBall' w hw)] at h
    exact h
  have hResidual : stripResidual D (S₀.map r.coordinate) z = 0 := by
    rw [r.actual_map]
    exact u.equation z hz
  have hResidual' : stripResidual D (S'.map 0) z = 0 := by
    rw [hMap']
    exact u.equation z hz
  have hZero : S₀.shiftedPairResidual ξ D z 0 = 0 := by
    rw [S₀.shiftedPairResidual_fullBoundedValue_zero D r.coordinate_core hz, hResidual, map_zero]
  have hZero' : S'.shiftedPairResidual η D z 0 = 0 := by
    rw [S'.shiftedPairResidual_fullBoundedValue_zero D S'.zero_mem_core hz, hResidual', map_zero]
  have hSmoothAt := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hInter := S₀.shiftedPairFirstJet_intertwines S' D ξ η
    isSymplectic_trineProductForm.isNondegenerate hξ hη hBall hBall' hPhysical F
    hz hSmoothAt hFrames hZero hZero' j
  have hOld := trineSpatial_coefficientFirstJet_eq_shiftedPair r.reference r.transport S₀ D
    r.tube_literal ξ hz (hBall z hzC) (hDom z hzC) j
  have hNew := trineSpatial_coefficientFirstJet_eq_shiftedPair u T' S' D
    hTube' η hz (hBall' z hzC) (hDom' z hzC) (stripFibreJetField F z j)
  rw [hJet' z hzC, r.background_jet z hzC, hOld, ← hInter, ← hNew]
  simp [hη0]

end JainFirst.Pairwise.TrineAmbient
