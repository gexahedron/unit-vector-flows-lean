module

public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Pairwise.NativeSelectedStageZeroDomain
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageSpatialPlanes
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.StripCore

/-!
# Geometry of arbitrary zeros in the same retained proper-stage tube

The actual height Hamiltonian, arbitrary compatible complex structure, full
boundary branes and retained frame provide the weak-regularity geometry.
All coefficient identities and vertical readouts are used on the ENTIRE
retained fibre ball. No smaller radius, new tube or unknown-solution
smoothness is assumed. The native finite-energy statement is separate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.SelectedStageZero

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
open JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)

/-- Actual ambient data for the ORIGINAL datum, including its arbitrary
time-dependent compatible structure and the true selected height field. -/
def ambientGeometry (A : StripData σ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    AmbientGeometry (A := Ambient) A where
  inclusion := sphereProductInclusion D
  inclusion_smooth := sphereProductInclusion_contMDiff D
  domain := sphereProductAmbientOpen D
  domain_open := (sphereProductAmbientOpen D).isOpen
  inclusion_mem := sphereProductInclusion_mem_ambientOpen D
  normalize := sphereProductNormalize D
  normalize_smooth := contMDiffOn_sphereProductNormalize D
  normalize_inclusion := sphereProductNormalize_inclusion D
  ambientJ := roundSpatialAmbientStructure D A.complexStructure
  ambientJ_smooth := contDiffOn_roundSpatialAmbientStructure D A.complexStructure
  ambientJ_inclusion := roundSpatialAmbientStructure_apply_inclusion D A.complexStructure
  ambientX := fun q ↦ spatialAmbientHeightField D axes q.2
  ambientX_smooth := ((spatialAmbientHeightField D axes).contDiff.comp contDiff_snd).contDiffOn
  ambientX_inclusion := by
    intro t y
    rw [spatialAmbientHeightField_eq]
    have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
    exact congrArg (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y)
      (congrFun (congrFun hHeight t) y).symm

def boundaryEmbedding (stage : Finset E) (side : Bool) :
    SmoothEmbedding (mixedStageBoundaryBrane G φ stage side).model Iₛ ∞
      (mixedStageBoundaryBrane G φ stage side).carrier P := by
  let B := mixedStageBoundaryBrane G φ stage side
  have hB := mixedStageBoundaryBrane_valid G φ stage side
  letI : IsManifold B.model ∞ B.carrier := hB.1
  exact {
    toContMDiffMap := ⟨B.embedding, hB.2.1.isSmoothEmbedding.contMDiff⟩
    isSmoothEmbedding_toFun := hB.2.1.isSmoothEmbedding }

theorem boundaryEmbedding_lagrangian (stage : Finset E) (side : Bool) :
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)).IsLagrangianEmbedding
      (mixedStageBoundaryBrane G φ stage side).model
      (boundaryEmbedding G φ stage side : (mixedStageBoundaryBrane G φ stage side).carrier → P) := by
  change (SmoothTwoForm.IsSymplectic.isNondegenerate
    (sphereProductForm_isSymplectic D)).IsLagrangianEmbedding
    (mixedStageBoundaryBrane G φ stage side).model
    (mixedStageBoundaryBrane G φ stage side).embedding
  exact (mixedStageBoundaryBrane_valid G φ stage side).2.1

theorem boundary_half_dimension (stage : Finset E) (side : Bool) :
    2 * Module.finrank ℝ (mixedStageBoundaryBrane G φ stage side).modelSpace =
      Module.finrank ℝ Fibre := by
  cases side
  · exact graphBranes_half_dimension G φ Floer.V2.Label.vertex
  · exact nativeStage_half_dimension stage

theorem background_smooth
    {A : StripData σ} {stage : Finset E} {input output : mixedStageChord G A stage}
    (u : Strip A input output)
    (T : StripProductTransport
      (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes))
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w =
      mixedStageCompatibleCoreSpatialJetAt G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w) :
    ContDiffOn ℝ ∞ (background : Point → Jets) Floer.closedStrip := by
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T
  have hχd : ContDiffOn ℝ ∞ (fderivWithin ℝ
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T)
      Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1 hχ).2
  have h := hχ.prodMk ((hχd.clm_apply (contDiffOn_const (c := ((1,0) : Point)))).prodMk
    (hχd.clm_apply (contDiffOn_const (c := ((0,1) : Point)))))
  exact h.congr hJet

theorem trace
    {A : StripData σ} {stage : Finset E} {input output : mixedStageChord G A stage}
    (u : Strip A input output)
    (T : StripProductTransport
      (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes))
    {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := P) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T)
    (side : Bool) (s : ℝ) (x : Fibre)
    (hx : x ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T side s) :
    S.tube ((s,if side then 1 else 0),x) ∈
      range (boundaryEmbedding G φ stage side) := by
  have ht : chordParameter (if side then (1 : ℝ) else 0) =
      (if side then chordFinish else chordStart) := by
    cases side <;> apply Subtype.ext <;> norm_num [projIcc]
  rw [← S.compactTube_pullback, hTube, ht]
  change mixedStageCompatibleCoreSpatialCompactTube G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T
    ((stripParameter s,if side then chordFinish else chordStart),x) ∈
      (mixedStageBoundaryBrane G φ stage side).support
  exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T side s x hx

/-- The literal original finite ambient readout at every regional completed
state. Its vertical inverse is established on the full retained tube ball. -/
def physicalReadout
    {A : StripData σ} {stage : Finset E} {input output : mixedStageChord G A stage}
    (u : Strip A input output)
    (T : StripProductTransport
      (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes))
    {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := P) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T) 4) (hb : b ∈ S.region) :
    PhysicalReadout (ambientGeometry axes A hH) S b Features where
  feature := mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
  feature_smooth := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T
  formula := mixedStageCompatibleCoreSpatialAmbient G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
  formula_smooth := contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u)
  readback := by
    intro w hw
    change sphereProductInclusion D (stripMap (S.map b) w) =
      mixedStageCompatibleCoreSpatialAmbient G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w,
          S.fullBoundedValue b w)
    rw [S.stripMap_eq_tube_fullBoundedValue hb hw]
    exact (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube w _).symm
  inverse := by
    intro w _hw
    have hx : S.fullBoundedValue b w ∈ ball (0 : Fibre) S.radius :=
      S.value_ball hb (closedStripValuePoint w)
    refine ⟨mixedStageCompatibleCoreSpatialRead G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w,
        S.fullBoundedValue b w), ?_⟩
    intro v
    simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      mixedStageCompatibleCoreSpatialRead_apply G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w,
          S.fullBoundedValue b w)
        (full_coefficientDomain G φ axes u T S hTube w _ hx) v

end JainFirst.Pairwise.SelectedStageZero
