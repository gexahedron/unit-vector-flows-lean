module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficientAlgebra
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! Varying the original node and positive disc scale does not rechoose
the ordinary finite coefficient maps. They are literally the maps of
the common actual midpoint geometry and the unmodified datum. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u w : MixedStageCompatibleCoreMap G stage)
  (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
    (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)

local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)

/-- Equality of the two actual finite coefficient functions, not a
mere family of separately bounded pointwise formulas. -/
theorem nativeDiscScaledSpatialCoefficients_eq_of_midpoint
    (h : u.straightened axes o = w.straightened axes o) :
    nativeDiscScaledSpatialPrincipal G φ axes u J = nativeDiscScaledSpatialPrincipal G φ axes w J ∧
      nativeDiscScaledSpatialZeroth G φ axes u J = nativeDiscScaledSpatialZeroth G φ axes w J := by
  have hA := nativeDiscSpatialAmbient_eq_of_midpoint G φ axes u (w := w) h
  constructor
  · funext q
    simp only [nativeDiscScaledSpatialPrincipal, mixedStageCompatibleCoreSpatialPrincipal,
      mixedStageCompatibleCoreSpatialRead, mixedStageCompatibleCoreSpatialComplex, hA]
  · funext q
    simp only [nativeDiscScaledSpatialZeroth, mixedStageCompatibleCoreSpatialHorizontal,
      mixedStageCompatibleCoreSpatialRead, mixedStageCompatibleCoreSpatialComplex, hA]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscScaledSpatialCoefficients_eq_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscScaledSpatialCoefficients_eq_of_midpoint

end JainFirst.Unconditional.DiscNonlinear
