module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Smoothness of the same original coordinate follows from smoothness of
its physical map. The original tube-frame inverse proves the full-fibre
vertical nondegeneracy, so no additional coordinate-regularity premise or
smaller source ball is introduced. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscFiniteEnergy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes)) {δ : ℝ}

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "Λ" => mixedStageCompatibleCoreSpatialAmbient G φ axes m
local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ planes)
  (hplanes : planes = mixedStageCompatibleCoreSpatialPlanes G φ axes m T)
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)

include hplanes hTube

/-- The original ambient readout at every regional state of the supplied
tube, allowing the retained plane index to be named by an equal type. -/
theorem ordinary_tube_ambient_readback
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) :
    EqOn (sphereProductInclusion (Dart E) ∘ stripMap (S.map b))
      (fun z ↦ Λ (χ z,S.fullBoundedValue b z)) Floer.closedStrip := by
  subst planes
  intro z hz
  change sphereProductInclusion (Dart E) (stripMap (S.map b) z) = _
  rw [S.stripMap_eq_tube_fullBoundedValue hb hz]
  exact (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube z _).symm

/-- The original frame proves the required finite readout domain on its
entire retained ball. This does not reselect the tube or its radius. -/
theorem ordinary_tube_full_coefficientDomain
    (z : Point) (v : Fibre) (hv : v ∈ ball 0 S.radius) :
    (χ z,v) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m := by
  subst planes
  change Injective (fiberDerivative Λ (χ z,v)) ∧
    Λ (χ z,v) ∈ sphereProductAmbientOpen (Dart E)
  refine ⟨?_,?_⟩
  · intro a b hab
    apply (S.tube_frame z v hv).symm.injective
    apply injective_sphereProductInclusion_mfderiv (S.tube (z,v))
    exact (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z v hv a).symm.trans
      (hab.trans (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z v hv b))
  · rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube z v]
    exact sphereProductInclusion_mem_ambientOpen (Dart E) _

/-- Physical smoothness implies closed-strip smoothness of the SAME
weighted coordinate in the original supplied tube. -/
theorem ordinary_tube_value_smooth_of_physicalSmooth
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hs : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip := by
  let ξ : Point → Fibre := S.fullBoundedValue b
  let y : Point → Ambient := sphereProductInclusion (Dart E) ∘ stripMap (S.map b)
  have hy : ContDiffOn ℝ ∞ y Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hs).contDiffOn
  have he := ordinary_tube_ambient_readback G φ axes m T S hplanes hTube b hb
  intro z hz
  have hv : ξ z ∈ ball 0 S.radius := by
    change S.fullBoundedValue b z ∈ _
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb (closedStripValuePoint z)
  have hdom := ordinary_tube_full_coefficientDomain G φ axes m T S hplanes hTube z (ξ z) hv
  exact contDiffWithinAt_of_parametricImage
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m) hz
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T z hz)
    (S.fullBoundedValue b).continuous.continuousWithinAt (hy z hz) he
    (mixedStageCompatibleCoreSpatialRead G φ axes m (χ z,ξ z)) (by
      intro v
      simpa only [fiberDerivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
        using mixedStageCompatibleCoreSpatialRead_apply G φ axes m _ hdom v)

end JainFirst.Unconditional.DiscFiniteEnergy
