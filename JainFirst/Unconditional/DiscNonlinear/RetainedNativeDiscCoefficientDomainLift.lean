module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Analysis.BoundedOpenComposition

/-! Coefficient maps of the original ordinary Floer equation on an already
supplied native tube, independent of any chart record or inverse. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)

variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))


/-- Lift the exact native coefficient cap to the actual bounded
background first-jet domain. All primary features are the original ones;
the unscaled jet slots are not subject to a false uniform bound. -/
theorem exists_nativeDiscCoefficientDomainLift
    (J₀ : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (r : ℝ)
    (U₀ : Set Features) (hU₀ : IsOpen U₀)
    (hRange : range (mixedStageCompatibleCoreSpatialFeatures G axes u T) ⊆ U₀)
    (hProd : U₀ ×ˢ ball (0 : Fibre) r ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
    (bg : Point →ᵇ Jets)
    (hCompact : closure (range bg) ⊆ Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G axes u T)) :
    ∃ (U : Set Jets), IsOpen U ∧
      ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialPrincipal G φ axes u J₀)
        (U ×ˢ ball (0 : Fibre) r) ∧
      ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J₀)
        (U ×ˢ ball (0 : Fibre) r) ∧
      bg ∈ boundedCompositionDomain U := by
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : bg ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  have hDomain : U ×ˢ ball (0 : Fibre) r ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u :=
    fun _ h ↦ hProd ⟨h.1, h.2⟩
  refine ⟨U, hU, ?_, ?_, hB⟩
  · exact (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes u _).mono hDomain
  · exact (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes u _).mono hDomain

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscCoefficientDomainLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscCoefficientDomainLift

end JainFirst.Unconditional.DiscNonlinear
