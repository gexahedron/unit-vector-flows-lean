module

public import JainFirst.Pairwise.NativeSelectedStageZeroGeometry
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeightedWeakCR
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Physical regularity data for the unchanged ordinary disc tube

The smooth centre is allowed to be off the equation.  Its original spatial
transport and the whole existing tube radius determine the coefficient
domain, both physical coefficients and the finite dimensional readout used
by weak elliptic regularity.  No replacement tube or zero is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscSmoothRecovery

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Features" => RoundGraphSpatialFeature E
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "β" => mixedStageCompatibleCoreSpatialJetAt G axes m T

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)

include hTube in
/-- The native tube's own invertible vertical frame puts its entire
existing fibre ball in the physical coefficient domain. -/
theorem ordinary_full_coefficientDomain (z : Point) (v : Fibre)
    (hv : v ∈ ball 0 S.radius) :
    (χ z,v) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m := by
  change Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes m)
      (χ z,v)) ∧ mixedStageCompatibleCoreSpatialAmbient G φ axes m (χ z,v) ∈
        sphereProductAmbientOpen D
  refine ⟨?_,?_⟩
  · let L : Fibre →L[ℝ] Ambient :=
      mfderiv Iₛ 𝓘(ℝ,Ambient) (sphereProductInclusion D) (S.tube (z,v))
    have hnorm (w : Fibre) : ‖L w‖ = ‖w‖ :=
      norm_mvfderiv_sphereProductInclusion D (S.tube (z,v)) w
    have hι : Injective L := (AddMonoidHomClass.isometry_of_norm L hnorm).injective
    intro a b hab
    apply (S.tube_frame z v hv).symm.injective
    apply hι
    exact (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z v hv a).symm.trans
      (hab.trans (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z v hv b))
  · rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube]
    exact sphereProductInclusion_mem_ambientOpen D _

omit [Fintype V] [DecidableEq E] in
/-- The actual first jets of an arbitrary smooth ordinary core, including
the two boundary lines, are smooth in their original coordinates. -/
theorem ordinary_offShell_jet_smooth : ContDiffOn ℝ ∞ β Floer.closedStrip := by
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ χ Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin
      JainFirst.Native.Slice.Block.uniqueDiffOn_closedStrip).1 hχ).2
  exact hχ.prodMk ((hD.clm_apply (contDiffOn_const (c := (1,0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0,1)))))

variable (A : StripData (sphereProductForm (Dart E)))
  (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)

local notation "J" => mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure
local notation "Z" => mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure

include hTube hH in
/-- Smoothness and exact readback of the true unscaled Hamiltonian
equation on every point of the original tube ball. -/
theorem ordinary_native_pair_geometry :
    ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ J (β p.1,p.2))
        (Floer.closedStrip ×ˢ ball (0:Fibre) S.radius) ∧
    ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ Z (β p.1,p.2))
        (Floer.closedStrip ×ˢ ball (0:Fibre) S.radius) ∧
    ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0:Fibre) S.radius,
      J (β z,v) = S.pairPrincipalInFrame A z v ∧
        Z (β z,v) = S.pairZerothResidualInFrame A z v := by
  have hJet := ordinary_offShell_jet_smooth G axes m T
  let K : Set (Point × Fibre) := Floer.closedStrip ×ˢ ball (0:Fibre) S.radius
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Point × Fibre → Point) K := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Point × Fibre → Fibre) K := contDiff_snd.contDiffOn
  have hFeatures : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ (β p.1,p.2)) K :=
    (hJet.comp hfst (fun _ hp ↦ hp.1)).prodMk hsnd
  have hDom (p : Point × Fibre) (hp : p ∈ K) :
      (β p.1,p.2) ∈ (fun q : RoundGraphSpatialJetFeatures E × Fibre ↦ (q.1.1,q.2)) ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    ordinary_full_coefficientDomain G φ axes m T S hTube p.1 p.2 hp.2
  refine ⟨(contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure).comp
      hFeatures hDom,
    (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure).comp
      hFeatures hDom,?_⟩
  intro z hz v hv
  have hd := ordinary_full_coefficientDomain G φ axes m T S hTube z v hv
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes m T S hTube A z
      (Ioo_subset_Icc_self hz) v hv hd,
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes m T S hTube A
      (mixedStageCompatibleCore_chordVectorField axes hH) z hz v hv hd⟩

include hTube in
/-- Finite dimensional physical readout of the unchanged off-shell tube.
Its actual vertical frame supplies the readout inverse. -/
def ordinary_native_physicalReadout
    (u : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4)
    (hu : u ∈ S.region) :
    PhysicalReadout (SelectedStageZero.ambientGeometry axes A hH) S u Features where
  feature := χ
  feature_smooth := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  formula := mixedStageCompatibleCoreSpatialAmbient G φ axes m
  formula_smooth := contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m
  readback := by
    intro z hz
    change sphereProductInclusion D (stripMap (S.map u) z) =
      mixedStageCompatibleCoreSpatialAmbient G φ axes m (χ z,S.fullBoundedValue u z)
    rw [S.stripMap_eq_tube_fullBoundedValue hu hz]
    exact (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube z _).symm
  inverse := by
    intro z _hz
    have hv : S.fullBoundedValue u z ∈ ball (0:Fibre) S.radius :=
      S.value_ball hu (closedStripValuePoint z)
    refine ⟨mixedStageCompatibleCoreSpatialRead G φ axes m (χ z,S.fullBoundedValue u z),?_⟩
    intro v
    simpa only [fiberDerivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using
      mixedStageCompatibleCoreSpatialRead_apply G φ axes m (χ z,S.fullBoundedValue u z)
        (ordinary_full_coefficientDomain G φ axes m T S hTube z _ hv) v

end JainFirst.Unconditional.DiscSmoothRecovery
