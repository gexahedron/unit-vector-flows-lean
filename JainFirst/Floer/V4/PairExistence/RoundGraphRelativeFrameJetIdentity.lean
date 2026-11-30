module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeFrameJetBound
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Intertwining the two literal geometric jet symbols at the selected relative strip. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Coefficients

variable (v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v)) {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ v T))
  (B : StripData (sphereProductForm (Dart E)))

local notation "g" => roundGraphSpatialPrincipal G φ v (StripData.complexStructure B)
local notation "f" => roundGraphSpatialZerothResidual G φ v (StripData.complexStructure B)
local notation "dom" => roundGraphSpatialCoefficientDomain G φ v
local notation "χ" => roundGraphSpatialFeatureMap G φ v T

theorem roundGraphSpatial_coefficientFirstJet_eq_shiftedPair
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ v T)
    (hHeight : chordVectorField B =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip)
    (hx : ξ z ∈ ball 0 S.radius) (hd : (χ z, ξ z) ∈ dom) (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet g f (roundGraphSpatialJetAt G φ v T z) (ξ z)
        (fderivWithin ℝ ξ closedStrip z (0, 1)) j = S.shiftedPairFirstJet B ξ z j := by
  let q := roundGraphSpatialJetAt G φ v T z
  let U := roundGraphSpatialPrimary ⁻¹' dom
  have hU : IsOpen U := (isOpen_roundGraphSpatialCoefficientDomain G φ v).preimage
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).continuous
  have hq : (q, ξ z) ∈ U := hd
  have hG := (((contDiffOn_roundGraphSpatialPrincipal G φ v B.complexStructure) _ hq).contDiffAt
      (hU.mem_nhds hq)).differentiableAt (by simp)
  have hF₀ := (((contDiffOn_roundGraphSpatialZerothResidual G φ v B.complexStructure) _ hq).contDiffAt
      (hU.mem_nhds hq)).differentiableAt (by simp)
  have hag : DifferentiableAt ℝ (fun x : Fibre ↦ (q, x)) (ξ z) :=
    ((hasFDerivAt_const q (ξ z)).prodMk (hasFDerivAt_id (ξ z))).differentiableAt
  have hF : DifferentiableAt ℝ (fun x : Fibre ↦ f (q, x)) (ξ z) := hF₀.comp (ξ z) hag
  have hNear : ∀ᶠ x : Fibre in 𝓝 (ξ z), (χ z, x) ∈ dom :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((isOpen_roundGraphSpatialCoefficientDomain G φ v).mem_nhds hd)
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hPG : (fun x : Fibre ↦ g (q, x)) =ᶠ[𝓝 (ξ z)] S.pairPrincipalInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact roundGraphSpatialPrincipal_eq_pair G φ v T S hTube B z hzC x hxb hxd
  have hPF : (fun x : Fibre ↦ f (q, x)) =ᶠ[𝓝 (ξ z)] S.pairZerothResidualInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact roundGraphSpatialZerothResidual_eq_pair G φ v T S hTube B hHeight z hz x hxb hxd
  exact S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet B ξ z g f q hG hF hPG hPF j

end Coefficients

variable {Collar : Set (Dart E → UnitSphere)}
  {A : RoundGraphRelativeHilbertPair G φ X Y Collar} {a : HilbertParameters}
  {input output : HamiltonianChord (A.data a) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {u : Strip (A.data a) input output} {δ : ℝ}
  (r : RoundGraphRelativeStripRegular G φ A a u δ)

local notation "v" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y r.reference
local notation "ξ" => r.chart.tube.fullBoundedValue r.coordinate
local notation "B" => RoundGraphRelativeHilbertPair.data A a

variable (T' : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T'))

local notation "η" => S'.fullBoundedValue 0
local notation "F" => roundGraphSpatialFrameChange G φ v₀ v r.chart.transport T' ξ η

/-- The actual old off-center and new centered geometric symbols intertwine
on every open-strip point and all three independent raw variation slots. -/
theorem RoundGraphRelativeStripRegular.frameChange_geometricJet
    (hTube' : S'.compactTube = roundGraphSpatialCompactTube G φ v T')
    (hMap' : S'.map 0 = u.map)
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ w ∈ closedStrip, background' w = roundGraphSpatialJetAt G φ v T' w)
    {z : Point} (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet
        (roundGraphSpatialPrincipal G φ v (StripData.complexStructure B))
        (roundGraphSpatialZerothResidual G φ v (StripData.complexStructure B))
        (background' z) 0 0 (stripFibreJetField F z j) =
      F z (spatialCoefficientFirstJet
        (roundGraphSpatialPrincipal G φ v₀ (StripData.complexStructure B))
        (roundGraphSpatialZerothResidual G φ v₀ (StripData.complexStructure B))
        (r.chart.background z) (ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) j) := by
  let S₀ := r.chart.tube
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  obtain ⟨hDom, hDom', ⟨hSmooth, _, _⟩, _⟩ :=
    RoundGraphRelativeStripRegular.frameChange_memLp G φ r T' S' background' hJet'
  have hR := S₀.core_subset_region r.coordinate_core
  have hR' := S'.zero_mem_region
  have hξ := contDiffOn_roundGraphSpatial_fullBoundedValue G φ v₀
    r.chart.transport S₀ r.coordinate r.coordinate_core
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
    rw [roundGraphSpatialFrameChange_eq_frames G φ v₀ v r.chart.transport T' S₀ S'
      r.chart.tube_literal hTube' r.coordinate 0 hR hR' hMap hw (hDom' w hw),
      S₀.frame_eq_tubeFrame_fullBoundedValue hR hw (hBall w hw),
      S'.frame_eq_tubeFrame_fullBoundedValue hR' hw (hBall' w hw)]
  have hResidual : stripResidual B (S₀.map r.coordinate) z = 0 := by
    rw [r.actual_map]
    exact u.equation z hz
  have hResidual' : stripResidual B (S'.map 0) z = 0 := by
    rw [hMap']
    exact u.equation z hz
  have hZero : S₀.shiftedPairResidual ξ B z 0 = 0 := by
    rw [S₀.shiftedPairResidual_fullBoundedValue_zero B r.coordinate_core hz, hResidual, map_zero]
  have hZero' : S'.shiftedPairResidual η B z 0 = 0 := by
    rw [S'.shiftedPairResidual_fullBoundedValue_zero B S'.zero_mem_core hz, hResidual', map_zero]
  have hSmoothAt := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hInter := S₀.shiftedPairFirstJet_intertwines S' B ξ η
    (sphereProductForm_isSymplectic D).isNondegenerate hξ hη hBall hBall' hPhysical F
    hz hSmoothAt hFrames hZero hZero' j
  have hHeight := roundGraphRelativeHilbertPair_vectorField G φ A a
  have hOld := roundGraphSpatial_coefficientFirstJet_eq_shiftedPair G φ v₀ r.chart.transport S₀ B
    r.chart.tube_literal hHeight ξ hz (hBall z hzC) (hDom z hzC) j
  have hNew := roundGraphSpatial_coefficientFirstJet_eq_shiftedPair G φ v T' S' B
    hTube' hHeight η hz (hBall' z hzC) (hDom' z hzC) (stripFibreJetField F z j)
  rw [hJet' z hzC, r.chart.background_jet z hzC, hOld, ← hInter, ← hNew]
  simp [hη0]

end JainFirst.Floer.V4
