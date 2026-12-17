module

public import JainFirst.Pairwise.MixedStageCompatibleCoreNativeChartTransition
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
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
variable {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
  (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
local notation "Straight" => u.straightened axes
local notation "Q" z:max => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "J₀" => potentialProductStructure D

variable {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)

include hH hK in
/-- Exact vertical derivative of the genuine finite geometric residual. -/
theorem fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_pair
    {z : Point} (hz : z ∈ openStrip) {b : RoundGraphSpatialJetFeatures E}
    (hb : b = mixedStageCompatibleCoreSpatialJetAt G axes u T z) :
    fderiv ℝ (fun x : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A).complexStructure (b, x)) 0 =
      fderiv ℝ (S.pairZerothResidualInFrame A z) 0 := by
  obtain ⟨U, r, _, hr, hRange, hDomain⟩ := exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u T
  have hEvent : (fun x : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A).complexStructure (b, x))
      =ᶠ[𝓝 (0 : Fibre)] S.pairZerothResidualInFrame A z := by
    filter_upwards [ball_mem_nhds (0 : Fibre) S.radius_pos, ball_mem_nhds (0 : Fibre) hr]
      with x hx hxr
    rw [hb]
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T S hK A (mixedStageCompatibleCore_chordVectorField axes hH) z hz x hx
      (hDomain ⟨hRange (mem_range_self (Q z)), hxr⟩)
  exact hEvent.fderiv_eq

include hH hK in
/-- The genuine nonlinear coefficient on the frozen end is the autonomous
chart coefficient with the actual spatial frame and its first derivative. -/
theorem fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {U : Set Point} (hU : IsOpen U) (hSource : ∀ w ∈ U ∩ openStrip, stripMap Straight w ∈ ψ.source)
    {W : Set (ℝ × P)} (hW : IsOpen W)
    (hRound : ∀ p ∈ W, A.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2)
    {z : Point} (hz : z ∈ U ∩ openStrip) (hz₀ : (z.2, S.tube (z, 0)) ∈ W)
    (hzero : S.pairZerothResidualInFrame A z 0 = 0)
    {b : RoundGraphSpatialJetFeatures E} (hb : b = mixedStageCompatibleCoreSpatialJetAt G axes u T z) :
    let K := fun w : Point ↦ mixedStageCompatibleCoreRotationChartTransition G axes u ψ (mixedStageCompatibleCoreRotationChartParameter G axes u T (Q w))
    let H := fun w : Point ↦ (K w).inverse
    fderiv ℝ (fun x : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A).complexStructure (b, x)) 0 =
      stripPullbackZerothOrder K H (stripEndChartPrincipal J₀ ψ (stripMap Straight))
        (stripEndChartZerothOrder J₀ ψ (stripMap Straight)) z := by
  let S₀ := S.undoHamiltonian A hω
  let Φ := S₀.coordinateTube ψ
  let K₀ := fun w : Point ↦ chartFibreFDeriv Φ w 0
  let K := fun w : Point ↦ mixedStageCompatibleCoreRotationChartTransition G axes u ψ (mixedStageCompatibleCoreRotationChartParameter G axes u T (Q w))
  let H := fun w : Point ↦ (K w).inverse
  let P₀ := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let w₀ := fun w : Point ↦ Φ (w, 0)
  let w := ψ ∘ stripMap Straight
  have hN : ∀ᶠ p in 𝓝 z, p ∈ U ∩ openStrip :=
    (hU.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds hz
  have hCentre {p : Point} (hp : p ∈ openStrip) : S₀.tube (p, 0) = stripMap Straight p :=
    (mixedStageCompatibleCore_undoHamiltonian_centre_frame G φ axes u T hH S hK (Ioo_subset_Icc_self hp)).1
  have hψ : S₀.tube (z, 0) ∈ ψ.source := (hCentre hz.2).symm ▸ hSource z hz
  have hGerm : K₀ =ᶠ[𝓝 z] K :=
    hN.mono fun _ hp ↦ mixedStageCompatibleCore_chartFibreFDeriv_undoHamiltonian_eq G φ axes u T hH S hK ψ hp.2 (hSource _ hp)
  have hValue : w₀ =ᶠ[𝓝 z] w := hN.mono fun _ hp ↦ congrArg (fun p : P ↦ ψ p) (hCentre hp.2)
  rw [fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T hH S hK hz.2 hb]
  have h := fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint S A axes
    (mixedStageCompatibleCore_chordVectorField axes hH) ψ hz.2 hW hRound hz₀ hψ hzero
  change _ = stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  rw [h]
  change stripPullbackZerothOrder K₀ (fun p ↦ (K₀ p).inverse) (P₀ ∘ w₀) (stripChartZerothOrder P₀ w₀) z =
    stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  simp only [stripPullbackZerothOrder, stripFibreCRCorrection, stripChartZerothOrder,
    Function.comp_apply, hGerm.eq_of_nhds, hGerm.fderiv_eq,
    hValue.eq_of_nhds, hValue.fderivWithin_eq_of_nhds, H]

end JainFirst.Pairwise
