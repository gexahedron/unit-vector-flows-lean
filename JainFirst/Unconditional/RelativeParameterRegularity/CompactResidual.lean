module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# A residual choice for all full chords of a compact comparison

Take the countable native cover before intersecting over the finite
families of input and output chords. No finiteness of strips is needed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 5400000

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × HilbertParameters


variable (low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br : HilbertParameters) (δ : ℝ)
  (L₀ L₁ : Set (Dart Edge → UnitSphere))

local notation "Fam" => (fun q : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₀)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₁)
/-- The relative parameter is fixed over every neck, solution and full
chord pair of the given ordered round trip. -/
def CompactFibreRegular (c : HilbertParameters) : Prop :=
  ∀ input output : HamiltonianChord A L₀ L₁, ∀ t : ℝ, 0 ≤ t →
    ∀ v : ContinuationStrip (Fam (t,c)) (Lo (t,c)) (Hi (t,c)) input.val output.val,
      CompactRegularAt low high Qf Qr bf br δ L₀ L₁ input.val output.val
        (nativePoint Fam Lo Hi input.val output.val (t,c) v)

/-- Positive-neck onto and zero-neck state regularity are applied to
the sections in the given charts for exactly these endpoints. -/
theorem residual_compact_fibre
    [Finite (HamiltonianChord A L₀ L₁)]
    (hLocal : ∀ i o : HamiltonianChord A L₀ L₁, ∀ p : Parameter,
      ∀ v : ContinuationStrip (Fam p) (Lo p) (Hi p) i.val o.val,
      OriginalCompactLocalZerosAt low high Qf Qr bf br p δ L₀ L₁ v.map i.val o.val)
    (hFace : ∀ i o : HamiltonianChord A L₀ L₁, ∀ p : Parameter,
      ∀ v : ContinuationStrip (Fam p) (Lo p) (Hi p) i.val o.val, p.1 = 0 →
      CompactIdentityRegularAt low high Qf Qr bf br p δ L₀ L₁ v.map i.val o.val) :
    ∀ᶠ c in residual HilbertParameters, CompactFibreRegular low high Qf Qr bf br δ L₀ L₁ c := by
  let : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  unfold CompactFibreRegular
  apply eventually_countable_forall.2
  intro i
  apply eventually_countable_forall.2
  intro o
  exact residual_native_relative Fam Lo Hi i.val o.val
    (CompactRegularAt low high Qf Qr bf br δ L₀ L₁ i.val o.val)
    (fun p v ↦ compact_local_regular_parameters low high Qf Qr bf br δ L₀ L₁ i.val o.val
      p v (hLocal i o p v))
    (fun p v ht ↦ compact_face_regular low high Qf Qr bf br δ L₀ L₁ i.val o.val
      p v (hFace i o p v ht))

end Compact
end JainFirst.Unconditional.RelativeParameterRegularity
