module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSuppliedPairReadback

/-! Literal readback on a supplied tube whose native plane index is
presented by an equal name. The existing tube is not reselected. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)

variable {s : Finset E} (u : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (u.straightened axes))

/-- Exactly the established finite coefficient identity for the literal
supplied tube, with an explicit dependent plane-index equality. -/
theorem nativeDiscSuppliedPairCoefficients_of_plane_eq
    (A : StripData (sphereProductForm D)) (δ : ℝ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {p : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Pt) δ p)
    (hp : p = mixedStageCompatibleCoreSpatialPlanes G φ axes u T)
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
  subst p
  exact nativeDiscSuppliedPairCoefficients G φ axes u T A δ hH S hTube U₀ hRange hProd bg hJet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscSuppliedPairCoefficients_of_plane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscSuppliedPairCoefficients_of_plane_eq

end JainFirst.Unconditional.DiscNonlinear
