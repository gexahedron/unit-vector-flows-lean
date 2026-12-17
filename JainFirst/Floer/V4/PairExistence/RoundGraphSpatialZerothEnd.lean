module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNativeChartTransition
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrozenRoundEnd
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
public import JainFirst.Native.StripAnalysis.GeometricTailFrame
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Floer.Strip

/-!
# The true spatial zeroth-order coefficient on the normalized graph end

The smooth finite displacement coefficient and the actual tube agree in a
fibre neighbourhood at zero. On the end the spatial tube Jacobian and
the chart centre agree in an ordinary cylindrical neighbourhood.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 120000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "axes" => roundGraphHeightAxes G φ X Y

variable {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
      (roundGraphSpatialPlanes G φ u T))
    (hK : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
    (hH : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)

include hH in
private theorem height_field :
    chordVectorField (I := Iₛ) A = fun _ ↦ (sphereProductForm D).hamiltonianVectorField (sphereProductHeight axes) := by
  have h : chordVectorField A = chordVectorField A₀ := by
    unfold chordVectorField
    rw [hH]
  exact h.trans (roundGraphHeightPairData_vectorField G φ X Y)

include hK hH in
/-- Exact vertical derivative of the genuine finite geometric residual. -/
theorem fderiv_roundGraphSpatialZerothResidual_eq_pair
    {z : Point} (hz : z ∈ openStrip) {b : RoundGraphSpatialJetFeatures E}
    (hb : b = roundGraphSpatialJetAt G φ u T z) :
    fderiv ℝ (fun x : Fibre ↦ roundGraphSpatialZerothResidual G φ u A.complexStructure (b, x)) 0 =
      fderiv ℝ (S.pairZerothResidualInFrame A z) 0 := by
  obtain ⟨U, r, _, hr, hRange, hDomain⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hEvent : (fun x : Fibre ↦ roundGraphSpatialZerothResidual G φ u A.complexStructure (b, x))
      =ᶠ[𝓝 (0 : Fibre)] S.pairZerothResidualInFrame A z := by
    filter_upwards [ball_mem_nhds (0 : Fibre) S.radius_pos, ball_mem_nhds (0 : Fibre) hr]
      with x hx hxr
    rw [hb]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u T S hK A (height_field G φ A hH) z hz x hx
      (hDomain ⟨hRange (mem_range_self (Q z)), hxr⟩)
  exact hEvent.fderiv_eq

include hK hH in
/-- The genuine nonlinear coefficient on the frozen end is the autonomous
chart coefficient with the actual spatial frame and its first derivative. -/
theorem fderiv_roundGraphSpatialZerothResidual_eq_endChart
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {U : Set Point} (hU : IsOpen U) (hSource : ∀ w ∈ U ∩ openStrip, stripMap v w ∈ ψ.source)
    {W : Set (ℝ × P)} (hW : IsOpen W)
    (hRound : ∀ p ∈ W, A.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2)
    {z : Point} (hz : z ∈ U ∩ openStrip) (hPoint : (z.2, S.tube (z, 0)) ∈ W)
    (hzero : S.pairZerothResidualInFrame A z 0 = 0)
    {b : RoundGraphSpatialJetFeatures E} (hb : b = roundGraphSpatialJetAt G φ u T z) :
    let K := fun w : Point ↦ roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T (Q w))
    let H := fun w : Point ↦ (K w).inverse
    fderiv ℝ (fun x : Fibre ↦ roundGraphSpatialZerothResidual G φ u A.complexStructure (b, x)) 0 =
      stripPullbackZerothOrder K H (stripEndChartPrincipal J₀ ψ (stripMap v))
        (stripEndChartZerothOrder J₀ ψ (stripMap v)) z := by
  let S₀ := S.undoHamiltonian A (hσ).isNondegenerate
  let Φ := S₀.coordinateTube ψ
  let K₀ := fun w : Point ↦ chartFibreFDeriv Φ w 0
  let K := fun w : Point ↦ roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T (Q w))
  let H := fun w : Point ↦ (K w).inverse
  let P₀ := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let w₀ := fun w : Point ↦ Φ (w, 0)
  let w := ψ ∘ stripMap v
  have hN : ∀ᶠ p in 𝓝 z, p ∈ U ∩ openStrip :=
    (hU.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds hz
  have hCentre {p : Point} (hp : p ∈ openStrip) : S₀.tube (p, 0) = stripMap v p :=
    (roundGraph_undoHamiltonian_centre_frame G φ u T S A hH hK (Ioo_subset_Icc_self hp)).1
  have hψ : S₀.tube (z, 0) ∈ ψ.source := (hCentre hz.2).symm ▸ hSource z hz
  have hGerm : K₀ =ᶠ[𝓝 z] K :=
    hN.mono fun _ hp ↦ roundGraph_chartFibreFDeriv_undoHamiltonian_eq G φ u T S A hH hK ψ hp.2 (hSource _ hp)
  have hValue : w₀ =ᶠ[𝓝 z] w := hN.mono fun _ hp ↦ congrArg (fun p : P ↦ ψ p) (hCentre hp.2)
  rw [fderiv_roundGraphSpatialZerothResidual_eq_pair G φ u T S hK A hH hz.2 hb]
  have h := fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint S A axes
    (height_field G φ A hH) ψ hz.2 hW hRound hPoint hψ hzero
  change _ = stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  rw [h]
  change stripPullbackZerothOrder K₀ (fun p ↦ (K₀ p).inverse) (P₀ ∘ w₀) (stripChartZerothOrder P₀ w₀) z =
    stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z
  simp only [stripPullbackZerothOrder, stripFibreCRCorrection, stripChartZerothOrder,
    Function.comp_apply, hGerm.eq_of_nhds, hGerm.fderiv_eq,
    hValue.eq_of_nhds, hValue.fderivWithin_eq_of_nhds, H]

end JainFirst.Floer.V4

