module

public import JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryGeometry
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.MixedStageSpatialPlanes

/-!
# Every original ordinary tube zero is smooth

This applies physical weak elliptic regularity to the literal paired residual
of any off-shell ordinary core, on the full existing coordinate region.
It includes the empty stage.  Zero existence and uniform inverse estimates
are neither assumed by the geometry nor asserted here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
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
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume : Measure Point).restrict Floer.openStrip

variable (stage : Finset E) (A : StripData (sphereProductForm (Dart E)))
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

/-- Full-region regularity of the actual completed tube, expressed
without changing its source plane field or physical value. -/
def NativeOrdinaryTubeZeroRegularity
    (S : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes) : Prop :=
  ∀ u : StripW1p δ planes 4, u ∈ S.region →
    (∀ᵐ z ∂ν, (u.val z).2.1 +
      S.pairPrincipalInFrame A z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ*|z.1|) • S.pairZerothResidualInFrame A z (S.fullBoundedValue u z) = 0) →
    (∀ side s, stripMap (S.map u) (s,if side then 1 else 0) ∈
      range (SelectedStageZero.boundaryEmbedding G φ stage side)) →
    ContDiffOn ℝ ∞ (S.fullBoundedValue u : Point → Fibre) Floer.closedStrip ∧
    ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (S.map u)) Floer.closedStrip ∧
    (u.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (S.fullBoundedValue u : Point → Fibre) ∧
    u ∈ S.core ∧ (∀ z ∈ Floer.openStrip, stripResidual A (S.map u) z = 0)

theorem NativeOrdinaryTubeZeroRegularity.of_heq
    {planes' : Bool → ℝ → Submodule ℝ Fibre}
    {S : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes}
    {R : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes'}
    (hPlanes : planes = planes') (h : HEq S R)
    (hR : NativeOrdinaryTubeZeroRegularity G φ stage A R) :
    NativeOrdinaryTubeZeroRegularity G φ stage A S := by
  subst planes'
  rw [eq_of_heq h]
  exact hR

variable {stage}

/-- The original Hamiltonian and boundary branes give closed-strip
regularity for every weak zero of this exact off-shell tube. -/
theorem ordinary_native_tube_zero_regular
    (axes : Dart E → Vec3) (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    (S : SpatialStripTube Iₛ (M := D → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hδ : 0 ≤ δ) : NativeOrdinaryTubeZeroRegularity G φ stage A S := by
  let : IsManifold (mixedStageBoundaryBrane G φ stage false).model ∞
      (mixedStageBoundaryBrane G φ stage false).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage false).1
  let : IsManifold (mixedStageBoundaryBrane G φ stage true).model ∞
      (mixedStageBoundaryBrane G φ stage true).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage true).1
  let : (mixedStageBoundaryBrane G φ stage false).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage false
  let : (mixedStageBoundaryBrane G φ stage true).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage true
  intro u hu hPairZero hTrace
  let β := mixedStageCompatibleCoreSpatialJetAt G axes m T
  let J (z : Point) (v : Fibre) :=
    mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure (β z,v)
  let Z (z : Point) (v : Fibre) :=
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure (β z,v)
  obtain ⟨hJ,hZ,hCoe⟩ := ordinary_native_pair_geometry G φ axes m T S hTube A hH
  have hsmall : ‖S.fullBoundedValue u‖ < S.radius := by
    have h := hu
    rw [S.region_eq_fullBoundedValue_preimage,mem_preimage,mem_ball_zero_iff] at h
    exact h
  have hZero : ∀ᵐ z ∂ν, (u.val z).2.1 +
      J z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ*|z.1|) • Z z (S.fullBoundedValue u z) = 0 := by
    filter_upwards [hPairZero,Floer.openStrip_ae] with z hz hzOpen
    have hv : S.fullBoundedValue u z ∈ ball 0 S.radius := by
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hu _
    obtain ⟨h₁,h₂⟩ := hCoe z hzOpen (S.fullBoundedValue u z) hv
    change J z (S.fullBoundedValue u z) = _ at h₁
    change Z z (S.fullBoundedValue u z) = _ at h₂
    rwa [h₁,h₂]
  have hWeak := S.isWeakCauchyRiemannOn_of_weighted_pair_zero hδ J Z u hZero
  exact completedWeakZero_regular
    (I₀ := (mixedStageBoundaryBrane G φ stage false).model)
    (N₀ := (mixedStageBoundaryBrane G φ stage false).carrier)
    (I₁ := (mixedStageBoundaryBrane G φ stage true).model)
    (N₁ := (mixedStageBoundaryBrane G φ stage true).carrier)
    (SelectedStageZero.ambientGeometry axes A hH) S
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D))
    (SelectedStageZero.boundaryEmbedding G φ stage false)
    (SelectedStageZero.boundaryEmbedding G φ stage true)
    (SelectedStageZero.boundaryEmbedding_lagrangian G φ stage false)
    (SelectedStageZero.boundaryEmbedding_lagrangian G φ stage true)
    (SelectedStageZero.boundary_half_dimension G φ stage false)
    (SelectedStageZero.boundary_half_dimension G φ stage true)
    J Z S.radius S.radius_pos le_rfl hJ hZ hCoe hδ u hu hsmall hWeak
    (hTrace false) (hTrace true)
    (ordinary_native_physicalReadout G φ axes m T S hTube A hH u hu)

end JainFirst.Unconditional.DiscSmoothRecovery
