module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Paper
public import JainFirst.Unconditional.RelativeParameterRegularity.Selected
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.SelectedTerminalWitness.Step
public import JainFirst.Pairwise.GenericGraphCirculation

/-! A kernel vector outside the image on the full edge set. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedTerminalWitness

open SelectedEdgeReplacement JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

open CompactBasedHomotopies

open CompactChainMaps CompactEndInverse CompactEndResidual
  CompactHomotopySmallEnergy RelativeParameterRegularity
open CompactCompositionFrames CompactCompositionInverse ContinuationWeight
  Native.StripAnalysis FixedContinuationEnergy RelativeIdentityRegularity
  ContinuationEndpointCompactness ContinuationBoundaryWeights
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.GraphCoefficients
  CylindricalEndBlocks SelectedWeight StageRegularity

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option quotPrecheck false
set_option synthInstance.maxSize 2300
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4608

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
variable {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)

open JainFirst.Pairwise.GenericCirculation JainFirst.Unconditional.MovingTotalHomotopy
  JainFirst.Floer.SplitProduct

variable (hb : G.Bridgeless)

local notation "f" => circulation G hb
local notation "full" => (Finset.univ : Finset E)
local notation "terminal" => HamiltonianChord (P₀.data full) G.vertexConstraint (edgeStage full)
local notation "orbits" => (fun x y : terminal ↦ IsolatedStrip x y)
local notation "terms" => (fun q ↦ (stageModuliWeight G φ f q.val : Coeff E))

theorem exclude_exact
    (base : ¬ StageExact G φ f ∅ (P₀.data ∅))
    (step : ∀ e, DropAt G φ e P₀ f) (s : Finset E) :
    ¬ StageExact G φ f s (P₀.data s) := by
  induction s using Finset.induction_on with
  | empty => exact base
  | insert e s he ih => exact fun h ↦ ih (step e s he h)

include hPacket hReg in
theorem terminal_witness
    (base : ¬ StageExact G φ f ∅ (P₀.data ∅))
    (step : ∀ e, DropAt G φ e P₀ f) :
    ∃ (fx : Fintype terminal) (fa : ∀ i o : terminal, Fintype (IsolatedStrip i o)),
      let _ := fx
      let _ := fa
      let d := (count orbits terms).mulVecLin
      ∃ x, d x = 0 ∧ ∀ y, d y ≠ x := by
  classical
  obtain ⟨fc,fa⟩ := fixedCompact_ordinary_endpoint_finite G φ P₀ hw
    (fun s hs i o u _ ↦ hReg s hs i o u) hPacket full
  let fx : Fintype terminal := @Fintype.ofFinite _ fc
  let fr : ∀ i o : terminal, Fintype (IsolatedStrip i o) := fun i o ↦ @Fintype.ofFinite _ (fa i o)
  refine ⟨fx,fr,?_⟩
  have hn := exclude_exact G φ P₀ hb base step full
  by_contra h
  apply hn
  refine ⟨fx,fr,?_⟩
  intro _ _ x hx
  by_contra hy
  exact h ⟨x,hx,fun y hxy ↦ hy ⟨y,hxy⟩⟩

end JainFirst.Unconditional.SelectedTerminalWitness
