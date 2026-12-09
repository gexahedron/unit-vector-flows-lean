module

public import JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeightedWeakCR
public import JainFirst.NativePairedCompletedZeroRegularity
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore

/-! The original weak equation on a smooth physical ordinary disc map is
pointwise. This keeps the actual nonzero preglue residual throughout and
never substitutes a native solution or a stationary centre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscPhysicalEquation

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ix" => sphereProductModel (Dart E)
local notation "μ" => ((volume : Measure Point).restrict openStrip)

/-- Any smooth physical regional weak zero in the literal ordinary tube
satisfies the actual Hamiltonian equation at every interior point. -/
theorem ordinary_native_zero_equation
    (S : SpatialStripTube Ix (M := Dart E → UnitSphere) δ planes)
    (hPlanes : planes = mixedStageCompatibleCoreSpatialPlanes G φ axes m T)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (D : StripData (sphereProductForm (Dart E)))
    (hHeight : chordVectorField D =
      fun _ ↦ (sphereProductForm (Dart E)).hamiltonianVectorField (sphereProductHeight axes))
    (hδ : 0 ≤ δ) (u : StripW1p δ planes 4) (hu : u ∈ S.region)
    (hWeak : ∀ᵐ z ∂μ, (u.val z).2.1 +
      S.pairPrincipalInFrame D z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ * |z.1|) • S.pairZerothResidualInFrame D z (S.fullBoundedValue u z) = 0)
    (hSmooth : ContMDiffOn 𝓘(ℝ,Point) Ix ∞ (stripMap (S.map u)) closedStrip) :
    ∀ z ∈ openStrip, stripResidual D (S.map u) z = 0 := by
  subst planes
  have hξ := ordinary_tube_coordinate_smooth G φ axes m T S hTube hu hSmooth
  have hRaw := S.fullBoundedValue_rawJet_of_contDiffOn hδ u hξ
  have hCore := S.mem_core_of_fullBoundedValue_contDiffOn hδ hu hξ
  let β := mixedStageCompatibleCoreSpatialJetAt G axes m T
  let J (z : Point) (v : Fibre) :=
    mixedStageCompatibleCoreSpatialPrincipal G φ axes m D.complexStructure (β z,v)
  let Z (z : Point) (v : Fibre) :=
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes m D.complexStructure (β z,v)
  obtain ⟨hJ,hZ,hCoe⟩ := ordinary_tube_pair_geometry G φ axes m T S hTube D hHeight
  have hSmall : ‖S.fullBoundedValue u‖ < S.radius := by
    have h := hu
    rw [S.region_eq_fullBoundedValue_preimage,mem_preimage,mem_ball_zero_iff] at h
    exact h
  have hZero : ∀ᵐ z ∂μ, (u.val z).2.1 +
      J z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ * |z.1|) • Z z (S.fullBoundedValue u z) = 0 := by
    filter_upwards [hWeak,Floer.openStrip_ae] with z hz hzOpen
    have hv : S.fullBoundedValue u z ∈ ball 0 S.radius := by
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hu _
    obtain ⟨h₁,h₂⟩ := hCoe z hzOpen (S.fullBoundedValue u z) hv
    change J z (S.fullBoundedValue u z) = _ at h₁
    change Z z (S.fullBoundedValue u z) = _ at h₂
    rwa [h₁,h₂]
  have hCR := S.isWeakCauchyRiemannOn_of_weighted_pair_zero hδ J Z u hZero
  have hClass := JainFirst.NativePairedCompletedZero.weak_classicalEquation
    S J Z S.radius hJ hZ u hSmall hξ hCR
  intro z hz
  apply (S.frame u z).injective
  rw [_root_.map_zero,S.frame_stripResidual_eq_pairCoefficients D hCore
    (S.fullBoundedValue u) hξ hRaw hz]
  have hv : S.fullBoundedValue u z ∈ ball 0 S.radius := by
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hu _
  rw [← (hCoe z hz _ hv).1,← (hCoe z hz _ hv).2,
    fderivWithin_of_mem_nhds (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hz)]
  exact hClass z hz

end JainFirst.Unconditional.DiscPhysicalEquation
