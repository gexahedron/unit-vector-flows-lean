module

public import JainFirst.Pairwise.TrineSpatialOffCenterFrameMaps
public import JainFirst.Pairwise.TrineSpatialOffCenterFrameJetIdentity
public import JainFirst.Floer.V4.PairExistence.SpatialStripFrameConjugacy
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Centered regularity of the selected actual trine strips

The retained genericity witness uses an off-center state. Its genuine
Fréchet derivative transports to the centered chart at the same physical
strip, with the original weight and both moving boundary conditions.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {δ : ℝ} (r : TrineSpatialOffCenterRegularity u δ)
  (T' : StripProductTransport (trineSpatialIndexedMap u.map))
  (S' : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T' (trineSpatialStripEdges u)))

local notation "Q" => trineSpatialPlanes u.map T' (trineSpatialStripEdges u)
local notation "g'" => trineSpatialResidualPrincipal u.map D
local notation "f'" => trineSpatialResidualZeroth u.map D

include r in
/-- Actual generic regularity survives the change to any centered native
trine tube with its literal background jets and physical boundary frames. -/
theorem TrineSpatialOffCenterRegularity.centered_derivative_onto
    (hδ : 0 ≤ δ)
    (hTube' : S'.compactTube = trineSpatialCompactTube u.map T')
    (hMap' : S'.map 0 = u.map)
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ Floer.closedStrip, background' z = trineSpatialResidualJetAt u.map T' z)
    (U' : Set Jets) (hU' : IsOpen U')
    (hG' : ContDiffOn ℝ ∞ g' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hF' : ContDiffOn ℝ ∞ f' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hBg' : background' ∈ boundedCompositionDomain U') :
    Surjective (fderiv ℝ (S'.spatialSection background' U' hU' g' f' hG' hF') 0) := by
  let S₀ := r.tube
  obtain ⟨forward, reverse, hForward, _, hLeft, hRight⟩ :=
    r.exists_frameMaps T' S' hδ hTube' hMap' background' hJet'
  have hξ := contDiffOn_trineSpatial_fullBoundedValue r.reference
    r.transport S₀ r.coordinate r.coordinate_core
  have hξi : ContDiffOn ℝ 1 (S₀.fullBoundedValue r.coordinate : Point → Fibre) Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hηi : ContDiffOn ℝ 1 (S'.fullBoundedValue (0 : StripW1p δ Q 4) : Point → Fibre)
      Floer.openStrip := by
    simp only [map_zero, FunLike.coe_zero]
    exact contDiff_const.contDiffOn
  have hSymbol : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      spatialCoefficientFirstJet g' f' (background' z) (S'.fullBoundedValue 0 z)
          (coordinateWeakDerivative (0 : StripW1p δ Q 4) z (0, 1))
          (stripFibreJetField forward.toFun z j) =
        forward.toFun z (spatialCoefficientFirstJet
          (trineSpatialResidualPrincipal r.reference.map D)
          (trineSpatialResidualZeroth r.reference.map D)
          (r.background z) (S₀.fullBoundedValue r.coordinate z)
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
    have h := r.frameChange_geometricJet T' S' hTube' hMap' background' hJet' hz j
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at h
    simpa only [map_zero, zero_apply] using h
  have hConj := S₀.spatialSection_fderiv_intertwines_fibreMap S'
    r.background r.features r.features_open
    (trineSpatialResidualPrincipal r.reference.map D)
    (trineSpatialResidualZeroth r.reference.map D)
    ((contDiffOn_trineSpatialResidualPrincipal r.reference.map D).mono r.domain) ((contDiffOn_trineSpatialResidualZeroth r.reference.map D).mono r.domain)
    background' U' hU' g' f' hG' hF' r.background_mem hBg'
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

include r in
/-- The transported derivative is the canonical actual centered operator,
independently of all auxiliary choices of background extension and radius. -/
theorem TrineSpatialOffCenterRegularity.centered_spatialRegularity
    (hδ : 0 ≤ δ) (hTube' : S'.compactTube = trineSpatialCompactTube u.map T')
    (hMap' : S'.map 0 = u.map) (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ Floer.closedStrip, background' z = trineSpatialResidualJetAt u.map T' z)
    (U' : Set Jets) (hU' : IsOpen U')
    (hG' : ContDiffOn ℝ ∞ g' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hF' : ContDiffOn ℝ ∞ f' (U' ×ˢ ball (0 : Fibre) S'.radius))
    (hBg' : background' ∈ boundedCompositionDomain U') : TrineSpatialRegularity u T' δ := by
  apply trineSpatialRegularity_of_surjective u T' S' background' U' hU' hG' hF' hBg' hJet'
  have hD := S'.spatialSection_hasFDerivAt_zero background' U' hU' g' f' hG' hF' hBg'
  rw [← hD.fderiv]
  exact r.centered_derivative_onto T' S' hδ hTube' hMap' background' hJet' U' hU' hG' hF' hBg'

include r in
/-- The selected off-center regularity applies to the very centered
operator witnessing the native relative-index theorem. -/
theorem TrineSpatialOffCenterRegularity.regularity_of_nativeIndex
    (hδ : 0 ≤ δ) {n : ℤ} (hIndex : TrineSpatialSectionHasIndex u T' δ n) :
    TrineSpatialRegularity u T' δ := by
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, _, _, _, _, _⟩ := hIndex
  exact r.centered_spatialRegularity T' S hδ hTube hMap background hJet U hU hG hF hBg

end JainFirst.Pairwise.TrineAmbient
