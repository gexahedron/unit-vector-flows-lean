module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# The selected auxiliary spheres and ordinary torus

Use finiteness for the original full chords and the same weight for the
local chart and identity face. The middle datum stays fixed throughout.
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

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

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

/-- The selected incoming and outgoing sphere bases are both used
indices of the full end tuple. Their middle data may differ. -/
theorem residual_selected_sphere
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    (s : Finset E) (k : Fin 3) (hi : i = endIndex edge s k)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br : HilbertParameters) :
    ∀ᶠ c in residual HilbertParameters, CompactFibreRegular Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br δ G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support c := by
  let : Finite (HamiltonianChord (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support) :=
    (hQ p i).2.2.2.2.2.2.1
  apply residual_compact_fibre
  · intro x y r v
    exact exists_selectedCompactRelative_localZeros G φ edge hSpec hRate p i Qf Qr bf br r
      (input := x) (output := y) v
  · intro x y r v ht
    exact selected_sphere_identity G φ edge hSpec hRate p i hEnd s k hi Qf Qr bf br r
      (input := x) (output := y) v ht

/-- All full chord pairs of the ordinary base, with its own local
packet and the given stage regularity at the common weight. -/
theorem residual_selected_torus
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (P₀ : OrdinaryStageFamily G φ a F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ) (s : Finset E)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (P₀.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P₀.data s))
    (bf br : HilbertParameters) :
    ∀ᶠ c in residual HilbertParameters, CompactFibreRegular Vertex (nativeStageBrane s)
      Qf Qr bf br δ G.vertexConstraint (edgeStage s) c := by
  let : Finite (mixedStageChord G (P₀.data s) s) := chordFiniteness G φ a F aL P₀ s
  apply residual_compact_fibre
  · intro x y r v
    exact exists_ordinaryRelative_localZeros G φ P₀ hWeight s Qf Qr bf br r
      (input := x) (output := y) v
  · intro x y r v ht
    exact selected_torus_identity G φ P₀ hWeight s hPacket hw hReg Qf Qr bf br r
      (input := x) (output := y) v ht

end JainFirst.Unconditional.RelativeParameterRegularity
