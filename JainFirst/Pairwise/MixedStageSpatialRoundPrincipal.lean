module

public import JainFirst.Pairwise.MixedStageSpatialSymplecticFrame
public import JainFirst.Pairwise.MixedStageSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageSpatialCoefficients
import all JainFirst.NativeInterface.V2.Application

/-!
# The true mixed-stage principal coefficient is one fixed round matrix

The spatial coefficient's Gram readout is the inverse of the native
vertical derivative. At zero displacement this sends the actual round
principal coefficient to the same constant model at every strip point.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "A" => mixedStageRoundData axes
local notation "U" => chordFlowStraightenedMap hω u
local notation "J₀" => potentialProductStructure D
local notation "χ" => mixedStageSpatialFeatureMap G axes u T
local notation "f" => mixedStageSpatialAmbient G φ axes u
local notation "ι" => sphereProductInclusion D
local notation "dι" => (mfderiv Iₛ Iₐ ι)
local notation "Q" z:max => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "centreFrame" z:max => mixedStageSpatialCentreFrame G axes u T (Q z)
local notation "origin" => U (stripTransportMidpoint, stripTransportMidpoint)
local notation "Jmodel" => StripProductTransport.modelStructure (u := U)

/-- The fixed almost complex structure at the original frame origin. -/
def mixedStageSpatialReferenceComplex : AlmostComplexStructure Fibre :=
  ((J₀).almostComplexStructureAt origin).transport (tangentSpaceCastModel Iₛ origin).toLinearEquiv

theorem mixedStageSpatialReferenceComplex_compatible :
    (StripProductTransport.modelSymplecticForm U).Compatible (mixedStageSpatialReferenceComplex G axes u) :=
  ((Native.Slice.Block.productStructure_compatible D).compatibleAt origin).transport
    (tangentSpaceCastModel Iₛ origin).toLinearEquiv

theorem mixedStageSpatialReferenceComplex_matrix :
    (mixedStageSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap = Jmodel := by
  apply ContinuousLinearMap.ext
  intro v
  change (mixedStageSpatialReferenceComplex G axes u) v = Jmodel v
  rw [mixedStageSpatialReferenceComplex, AlmostComplexStructure.transport_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rfl

private theorem mixedStageSpatialCentreAmbient_eq (z : Point) :
    f (χ z, 0) = ι (u.map (Q z)) := by
  have h := congrFun (mixedStageSpatialAmbient_eq_compactTube G φ axes u T (Q z)) 0
  simpa only [mixedStageSpatialFeatureMap, Function.comp_apply, mixedStageSpatialCompactTube_zero] using h

/-- The true principal coefficient of the selected nonlinear section is
constant on the original moving-boundary strip, without an end-only premise. -/
theorem mixedStageSpatialPrincipal_eq_fixedRound (z : Point) (hz : z ∈ closedStrip) (b c : Features) :
    mixedStageSpatialPrincipal G φ axes u (A).complexStructure ((χ z, (b, c)), 0) = Jmodel := by
  let y := u.map (Q z)
  let p := (χ z, (0 : Fibre))
  let L := fiberDerivative f p
  let R := mixedStageSpatialRead G φ axes u p
  let M := mixedStageSpatialComplex G φ axes u (A).complexStructure p
  have hp : f p = ι y := mixedStageSpatialCentreAmbient_eq G φ axes u T z
  have hdom : p ∈ mixedStageSpatialCoefficientDomain G φ axes u :=
    ⟨mixedStageSpatialFiberDerivative_center_injective G φ axes u T (Q z),
      hp.symm ▸ sphereProductInclusion_mem_ambientOpen D y⟩
  have hL (v : Fibre) : L v = dι y ((centreFrame z) v) := by
    simpa only [L, p, mixedStageSpatialFeatureMap] using
      mixedStageSpatialVertical_eq_centreFrame G φ axes u T (Q z) v
  have hM (v : TangentSpace Iₛ y) : M (dι y v) = dι y ((J₀).toEndomorphism y v) := by
    change mixedStageSpatialComplex G φ axes u (A).complexStructure (χ z, 0) (dι y v) = _
    unfold mixedStageSpatialComplex
    change roundSpatialAmbientStructure D (A).complexStructure ((χ z).1, f p) (dι y v) = _
    rw [mixedStageSpatialFeatureMap_time G axes u T hz, hp,
      roundSpatialAmbientStructure_apply_inclusion]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  change R (M (L v)) = Jmodel v
  rw [hL, hM, ← mixedStageSpatialCentreFrame_intertwines_round G axes u T (Q z), ← hL]
  exact mixedStageSpatialRead_apply G φ axes u p hdom (Jmodel v)

end JainFirst.Pairwise
