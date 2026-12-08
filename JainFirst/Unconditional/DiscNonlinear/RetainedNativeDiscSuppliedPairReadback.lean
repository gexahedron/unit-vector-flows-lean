module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Pairwise.MixedStageCompatibleCoreEnds
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification

/-! Coefficient maps of the original ordinary Floer equation on an already
supplied native tube, independent of any chart record or inverse. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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

local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes u T


/-- The finite features of the supplied original background give the
original native equation on this exact S, for all displacements in its
actual fibre radius. This does not choose a tube or a pointwise value. -/
theorem nativeDiscSuppliedPairCoefficients
    (A : StripData (sphereProductForm D)) (δ : ℝ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube Iₛ (M := Pt) δ Planes)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (U₀ : Set Features)
    (hRange : range (mixedStageCompatibleCoreSpatialFeatures G axes u T) ⊆ U₀)
    (hProd : U₀ ×ˢ ball (0 : Fibre) S.radius ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
    (bg : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip, bg z = mixedStageCompatibleCoreSpatialJetAt G axes u T z) :
    ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
        mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure (bg z, v) =
          S.pairPrincipalInFrame A z v ∧
        mixedStageCompatibleCoreSpatialZerothResidual G φ axes u A.complexStructure (bg z, v) =
          S.pairZerothResidualInFrame A z v := by
  intro z hz v hv
  have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
  have hDom : (mixedStageCompatibleCoreSpatialFeatureMap G axes u T z, v) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u :=
    hProd ⟨hRange (mem_range_self _), hv⟩
  rw [hJet z (Ioo_subset_Icc_self hz)]
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes u T S hTube A
      z (Ioo_subset_Icc_self hz) v hv hDom,
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T S hTube A hHeight
      z hz v hv hDom⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscSuppliedPairCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscSuppliedPairCoefficients

end JainFirst.Unconditional.DiscNonlinear
