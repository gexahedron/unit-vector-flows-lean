module

public import JainFirst.Pairwise.MixedStageNativeChartTransition
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrozenRoundEnd
public import JainFirst.Native.StripAnalysis.GeometricTailFrame
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The zeroth-order coefficient of the actual mixed-stage nonlinear section
is exactly the pullback of the genuine straightened end-chart coefficient. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "A" => mixedStageRoundData axes
local notation "Straight" => chordFlowStraightenedMap hω u
local notation "Q" z:max => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "J₀" => potentialProductStructure D

variable {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageSpatialCompactTube G φ axes u T)

include hK in
/-- Exact vertical derivative of the genuine finite geometric residual. -/
theorem fderiv_mixedStageSpatialZerothResidual_eq_pair
    {z : Point} (hz : z ∈ openStrip) {b : RoundGraphSpatialJetFeatures E}
    (hb : b = mixedStageSpatialJetAt G axes u T z) :
    fderiv ℝ (fun x : Fibre ↦ mixedStageSpatialZerothResidual G φ axes u (A).complexStructure (b, x)) 0 =
      fderiv ℝ (S.pairZerothResidualInFrame A z) 0 := by
  obtain ⟨U, r, _, hr, hRange, hDomain⟩ := exists_mixedStageSpatialCoefficientDomain G φ axes u T
  have hEvent : (fun x : Fibre ↦ mixedStageSpatialZerothResidual G φ axes u (A).complexStructure (b, x))
      =ᶠ[𝓝 (0 : Fibre)] S.pairZerothResidualInFrame A z := by
    filter_upwards [ball_mem_nhds (0 : Fibre) S.radius_pos, ball_mem_nhds (0 : Fibre) hr]
      with x hx hxr
    rw [hb]
    exact mixedStageSpatialZerothResidual_eq_pair G φ axes u T S hK A (by rfl) z hz x hx
      (hDomain ⟨hRange (mem_range_self (Q z)), hxr⟩)
  exact hEvent.fderiv_eq

include hK in
/-- The genuine nonlinear coefficient on the frozen end is the autonomous
chart coefficient with the actual spatial frame and its first derivative. -/
theorem fderiv_mixedStageSpatialZerothResidual_eq_endChart
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {U : Set Point} (hU : IsOpen U) (hSource : ∀ w ∈ U ∩ openStrip, stripMap Straight w ∈ ψ.source)
    {z : Point} (hz : z ∈ U ∩ openStrip)
    (hzero : S.pairZerothResidualInFrame A z 0 = 0)
    {b : RoundGraphSpatialJetFeatures E} (hb : b = mixedStageSpatialJetAt G axes u T z) :
    let K := fun w : Point ↦ mixedStageRotationChartTransition G axes u ψ (mixedStageRotationChartParameter G axes u T (Q w))
    let H := fun w : Point ↦ (K w).inverse
    fderiv ℝ (fun x : Fibre ↦ mixedStageSpatialZerothResidual G φ axes u (A).complexStructure (b, x)) 0 =
      stripPullbackZerothOrder K H (stripEndChartPrincipal J₀ ψ (stripMap Straight))
        (stripEndChartZerothOrder J₀ ψ (stripMap Straight)) z := by
  let S₀ := S.undoHamiltonian A hω
  let Φ := S₀.coordinateTube ψ
  let K₀ := fun w : Point ↦ chartFibreFDeriv Φ w 0
  let K := fun w : Point ↦ mixedStageRotationChartTransition G axes u ψ (mixedStageRotationChartParameter G axes u T (Q w))
  let H := fun w : Point ↦ (K w).inverse
  let P₀ := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let w₀ := fun w : Point ↦ Φ (w, 0)
  let w := ψ ∘ stripMap Straight
  have hN : ∀ᶠ p in 𝓝 z, p ∈ U ∩ openStrip :=
    (hU.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds hz
  have hCentre {p : Point} (hp : p ∈ openStrip) : S₀.tube (p, 0) = stripMap Straight p :=
    (mixedStage_undoHamiltonian_centre_frame G φ axes u T S hK (Ioo_subset_Icc_self hp)).1
  have hψ : S₀.tube (z, 0) ∈ ψ.source := (hCentre hz.2).symm ▸ hSource z hz
  have hGerm : K₀ =ᶠ[𝓝 z] K :=
    hN.mono fun _ hp ↦ mixedStage_chartFibreFDeriv_undoHamiltonian_eq G φ axes u T S hK ψ hp.2 (hSource _ hp)
  have hValue : w₀ =ᶠ[𝓝 z] w := hN.mono fun _ hp ↦ congrArg (fun p : P ↦ ψ p) (hCentre hp.2)
  rw [fderiv_mixedStageSpatialZerothResidual_eq_pair G φ axes u T S hK hz.2 hb]
  have h := fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint S A axes
    (by rfl) ψ hz.2 (U := univ) isOpen_univ (fun _ _ ↦ rfl) (mem_univ _) hψ hzero
  change _ = stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  rw [h]
  change stripPullbackZerothOrder K₀ (fun p ↦ (K₀ p).inverse) (P₀ ∘ w₀) (stripChartZerothOrder P₀ w₀) z =
    stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  simp only [stripPullbackZerothOrder, stripFibreCRCorrection, stripChartZerothOrder,
    Function.comp_apply, hGerm.eq_of_nhds, hGerm.fderiv_eq,
    hValue.eq_of_nhds, hValue.fderivWithin_eq_of_nhds, H]

end JainFirst.Pairwise
