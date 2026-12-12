module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
public import JainFirst.Unconditional.CylindricalEndData.Selection.Interfaces
public import JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Native.StripAnalysis
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 220000

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The selected auxiliary sphere member is regular on *all* strips of
every used end. The nonstationary part is the original joint selection.
The stationary part uses its common spectral certificate at the same p. -/
theorem selected_sphere_regular
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    (s : Finset E) (k : Fin 3)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p (endIndex edge s k)) (endIndex edge s k)}
    (v : Strip (Q.data p (endIndex edge s k)) input output) :
    ActualStripStateRegular Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)) δ v := by
  by_cases hv : v.Nonstationary
  · exact hEnd s k v hv
  let i := endIndex edge s k
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  obtain ⟨hw,_,hF⟩ := hGap i input
  exact stationary_physical
    Vertex (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl hw.1 hw.2 hF v hv

end JainFirst.Unconditional.RelativeIdentityRegularity
