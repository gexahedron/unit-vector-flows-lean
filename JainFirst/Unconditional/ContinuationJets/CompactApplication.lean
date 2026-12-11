module

public import JainFirst.Unconditional.ContinuationJets.RetainedFamilies
public import JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry
public import JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry

/-!
# Physical jets for each original compact continuation member

The original brane presentation and exact endpoint collars discharge all
geometric bootstrap interfaces. No change is made to the supplied retained
families. The only analytic state hypotheses in the output are the original
coherent producer clauses and its three separate recovery predecessors.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] compactFramesJetProper

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

/-- Full physical jets for both signs of the supplied compact continuation
frame family. Closedness is geometric input, proved for every paper label
in the final all-nine application; it is not inferred from nondegeneracy. -/
theorem compactPhysicalJets_of_nondegenerateEnd
    {K : ContinuationData form} {A Pm Pp : StripData form}
    {L₀ L₁ : Set M} {δ : ℝ}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}
    (frame : NondegenerateEnd A L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ frame.low) (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (hδ : 0 ≤ δ)
    (hm : NegativeExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) Pm L₀ L₁)
    (hp : PositiveExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) Pp L₀ L₁) :
    CompactPhysicalJets T := by
  apply compactPhysicalJets_of_upgrades T hδ
  · intro input output u v hv hval
    exact compact_native_jets_of_nondegenerateEnd frame hc₀ hc₁ u hv hval
  · intro input output u length hLength v hv hval
    exact compact_negative_endpoint_jets_of_nondegenerateEnd frame hc₀ hc₁ hm
      u length hLength hv hval
  · intro input output u length hLength v hv hval
    exact compact_positive_endpoint_jets_of_nondegenerateEnd frame hc₀ hc₁ hp
      u length hLength hv hval

end JainFirst.Unconditional.ContinuationJets
