module

public import JainFirst.Pairwise.MixedStageRelativeEuclideanReadout
public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition

/-!
# The actual normalized proper-stage endpoint planes

A pair of strips with the same ordered ends sees the same adapted chord
chart. Its true displacement differential is the existing physical
rotation-chart transition at the compactified midpoint. The geometry's
unitary comparison transports either of the chart's true limiting planes
from the first analytic fibre to the second.
-/

public noncomputable section

open Manifold Matrix TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E) (axes : Dart E → Vec3)
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "UGroup" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "midEnd" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "SphereTarget" => (D → UnitSphere)

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u v : Strip data input output)

local notation "u₀" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "v₀" => MixedStageCompatibleCoreMap.ofStrip G v
local notation "U₀" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes
local notation "U₁" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G v) axes

/-- The actual inverse end-chart frame in the chosen Euclidean model. -/
def mixedStageRelativeEndpointModel {n : ℕ}
    (T : StripProductTransport U₀) (e : Fibre ≃L[ℝ] H n)
    (d : Bool)
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) SphereTarget Fibre ∞)
    (hp : U₀ (midEnd d) ∈ ψ.source) : Fibre ≃L[ℝ] H n :=
  ((T.tangentFromModel (midEnd d)).trans (partialChartFrame ψ (U₀ (midEnd d)) hp)).symm.trans e

/-- Before the Euclidean coordinate change, the direct frame is the
actual ambient transition already used by the native analytic chart. -/
theorem mixedStageRelativeEndpointModel_direct
    (T : StripProductTransport U₀) (d : Bool)
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) SphereTarget Fibre ∞)
    (hp : U₀ (midEnd d) ∈ ψ.source) :
    mixedStageCompatibleCoreRotationChartTransition G axes u₀ ψ
      (mixedStageCompatibleCoreRotationChartParameter G axes u₀ T (midEnd d)) =
      ((T.tangentFromModel (midEnd d)).trans
        (partialChartFrame ψ (U₀ (midEnd d)) hp)).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ mixedStageCompatibleCoreRotationChartTransition_eq G axes u₀ T ψ
    (midEnd d) hp x

/-- Both normalized actual end models have one unitary identification of
the two limiting boundary planes. The comparison works for either actual
chart plane, so it does not rechoose one unitary for each side. -/
theorem mixedStageRelativeEndpointModel_map_plane {n : ℕ}
    (T : StripProductTransport U₀) (S : StripProductTransport U₁)
    (e f : Fibre ≃L[ℝ] H n)
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (d : Bool)
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) SphereTarget Fibre ∞)
    (hu : U₀ (midEnd d) ∈ ψ.source) (hv : U₁ (midEnd d) ∈ ψ.source)
    (B : UGroup n)
    (hB : ∀ x : Fibre, stripUnitaryComplexFrame B (e x) =
      f (modelComparison T S (midEnd d) (midEnd d) x))
    (Q : Submodule ℝ Fibre) :
    (Q.map (mixedStageRelativeEndpointModel G axes u T e d ψ hu).toLinearMap).map
      ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ) =
      Q.map (mixedStageRelativeEndpointModel G axes v S f d ψ hv).toLinearMap := by
  let q : Square := midEnd d
  let A := (T.tangentFromModel q).trans (partialChartFrame ψ (U₀ q) hu)
  let A' := (S.tangentFromModel q).trans (partialChartFrame ψ (U₁ q) hv)
  have heq : U₀ q = U₁ q :=
    (mixedStageRelativeStraightenedEnds G axes u hH d _).trans
      (mixedStageRelativeStraightenedEnds G axes v hH d _).symm
  have hc : ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ).comp
      (A.symm.trans e).toLinearMap = (A'.symm.trans f).toLinearMap := by
    apply LinearMap.ext
    intro x
    change stripUnitaryComplexFrame B (e (A.symm x)) = f (A'.symm x)
    exact (hB (A.symm x)).trans (congrArg f (modelComparison_chartInverse T S ψ heq hu hv x))
  change (Q.map (A.symm.trans e).toLinearMap).map
    ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ) = Q.map (A'.symm.trans f).toLinearMap
  rw [← Submodule.map_comp, hc]

end JainFirst.Pairwise
