module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmModels
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge

/-!
# Physical boundary readouts of the retained proper-stage operator

A readout keeps the actual supplied native transport. Its Euclidean coordinates
are complex and symplectic; the common axial normalization acts on its two
literal boundary-plane frames. There is no index or energy assertion in this
geometric carrier. The original selected-section constructor is proved separately.
-/

@[expose] public noncomputable section

open Complex Manifold Matrix Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "H" => EuclideanSpace ℂ (Fin (dimension (E := E) + 1))
local notation "UGroup" => Matrix.unitaryGroup (Fin (dimension (E := E) + 1)) ℂ
local notation "End" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)

/-- Genuine analytic boundary frames in one normalization of the original
physical transport. All fields are geometric coordinate data. -/
structure BoundaryReadout
    {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G data stage}
    (u : Strip data i o)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes)) where
  coords : Fibre ≃L[ℝ] H
  complex : ∀ y, coords (modelStructure
    (u := (MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) y) = Complex.I • coords y
  symplectic : ∀ y z, (inner ℂ (coords y) (coords z)).im =
    modelSymplecticForm ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) y z
  axial : C(I, UGroup)
  boundary : Bool → I → H ≃L[ℂ] H
  continuous_boundary : ∀ b : Bool, Continuous fun t ↦ (boundary b t : H →L[ℂ] H)
  plane : ∀ (b : Bool) (s : ℝ),
    (realSubspace (Fin (dimension (E := E) + 1))).map
      ((boundary b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      ((mixedStageCompatibleCoreSpatialPlanes G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G u) T b s).map coords.toLinearMap).map
          ((stripUnitaryComplexFrame (axial (stripParameter s))).toLinearMap.restrictScalars ℝ)

namespace BoundaryReadout

variable {G φ axes}

/-- The measured lower-minus-upper squared-determinant angle of the actual
normalized boundary planes. -/
def angle
    {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G data stage}
    {u : Strip data i o}
    {T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes)}
    (R : BoundaryReadout G φ axes u T) : ℝ :=
  complexBoundaryAngle R.boundary R.continuous_boundary

end BoundaryReadout

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
