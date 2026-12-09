module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeFrameMaps
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeFrameJetIdentity
public import JainFirst.Floer.V4.PairExistence.SpatialStripFrameConjugacy
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# Centered regularity of the selected actual graph strips

The retained genericity witness uses an off-center state. Its genuine
Fréchet derivative transports to the centered chart at the same physical
strip, with the original weight and both moving boundary conditions.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  {A : RoundGraphRelativeHilbertPair G φ X Y Collar} {a : HilbertParameters}
  {input output : HamiltonianChord (A.data a) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {u : Strip (A.data a) input output} {δ : ℝ}
  (r : RoundGraphRelativeStripRegular G φ A a u δ)

local notation "v" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y r.reference
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Br" b => graphBranes G φ (V2.decoration b)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T' : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T'))

local notation "Q" => roundGraphSpatialPlanes G φ v T'
local notation "g'" => roundGraphSpatialPrincipal G φ v
  (StripData.complexStructure (RoundGraphRelativeHilbertPair.data A a))
local notation "f'" => roundGraphSpatialZerothResidual G φ v
  (StripData.complexStructure (RoundGraphRelativeHilbertPair.data A a))

include r in
/-- Actual generic regularity survives the change to any centered native
graph tube with its literal background jets and physical boundary frames. -/
theorem RoundGraphRelativeStripRegular.centered_derivative_onto
    (hδ : 0 ≤ δ)
    (hTube' : S'.compactTube = roundGraphSpatialCompactTube G φ v T')
    (hMap' : S'.map 0 = u.map)
    (hTrace' : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S'.map 0) (s, if side then 1 else 0))),
      S'.frame 0 (s, if side then 1 else 0) x ∈ Q side s ↔
        (Br (if side then Y else X)).TangentAt
          (stripMap (S'.map 0) (s, if side then 1 else 0)) x)
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z)
    (U' : Set Jets) (hU' : IsOpen U')
    (hG' : ContDiffOn ℝ ∞ g' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hF' : ContDiffOn ℝ ∞ f' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hBg' : background' ∈ boundedCompositionDomain U') :
    Surjective (fderiv ℝ (S'.spatialSection background' U' hU' g' f' hG' hF') 0) := by
  let S₀ := r.chart.tube
  obtain ⟨forward, reverse, hForward, _, hLeft, hRight⟩ :=
    r.exists_frameMaps G φ T' S' hTube' hMap' hTrace' background' hJet'
  have hξ := contDiffOn_roundGraphSpatial_fullBoundedValue G φ v₀
    r.chart.transport S₀ r.coordinate r.coordinate_core
  have hξi : ContDiffOn ℝ 1 (S₀.fullBoundedValue r.coordinate : Point → Fibre) openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hηi : ContDiffOn ℝ 1 (S'.fullBoundedValue (0 : StripW1p δ Q 4) : Point → Fibre)
      openStrip := by
    simp only [map_zero, FunLike.coe_zero]
    exact contDiff_const.contDiffOn
  have hSymbol : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      spatialCoefficientFirstJet g' f' (background' z) (S'.fullBoundedValue 0 z)
          (coordinateWeakDerivative (0 : StripW1p δ Q 4) z (0, 1))
          (stripFibreJetField forward.toFun z j) =
        forward.toFun z (spatialCoefficientFirstJet
          (roundGraphSpatialPrincipal G φ v₀ (A.data a).complexStructure)
          (roundGraphSpatialZerothResidual G φ v₀ (A.data a).complexStructure)
          (r.chart.background z) (S₀.fullBoundedValue r.coordinate z)
          (coordinateWeakDerivative r.coordinate z (0, 1)) j) := by
    filter_upwards [S₀.coordinateWeakDerivative_ae_fderiv hδ r.coordinate hξi,
      S'.coordinateWeakDerivative_ae_fderiv hδ 0 hηi,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hd hd' hz
    intro j
    have hZero : coordinateWeakDerivative (0 : StripW1p δ Q 4) z (0, 1) = 0 := by
      rw [hd']
      simp only [map_zero, FunLike.coe_zero, fderiv_zero, Pi.zero_apply,
        zero_apply]
    rw [hForward, hd, hZero]
    have h := r.frameChange_geometricJet G φ T' S' hTube' hMap' background' hJet' hz j
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at h
    simpa only [map_zero, zero_apply] using h
  have hConj := S₀.spatialSection_fderiv_intertwines_fibreMap S'
    r.chart.background r.chart.features r.chart.features_open
    (roundGraphSpatialPrincipal G φ v₀ (A.data a).complexStructure)
    (roundGraphSpatialZerothResidual G φ v₀ (A.data a).complexStructure)
    (r.chart.gSmooth a) (r.chart.fSmooth a)
    background' U' hU' g' f' hG' hF' r.chart.background_mem hBg'
    r.coordinate (S₀.core_subset_region r.coordinate_core) 0 S'.zero_mem_region forward hSymbol
  have hLeftAE : ∀ᵐ z ∂μ, ∀ x, reverse.toFun z (forward.toFun z x) = x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hLeft z (Ioo_subset_Icc_self hz)
  have hRightAE : ∀ᵐ z ∂μ, ∀ x, forward.toFun z (reverse.toFun z x) = x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hRight z (Ioo_subset_Icc_self hz)
  let target := forward.targetEquiv reverse hLeftAE hRightAE 4
  intro y
  obtain ⟨z, rfl⟩ := target.surjective y
  obtain ⟨b, hb⟩ := r.derivative_onto z
  refine ⟨forward.sourceMap δ 4 b, ?_⟩
  exact (DFunLike.congr_fun hConj b).trans (congrArg target hb)

end JainFirst.Floer.V4
