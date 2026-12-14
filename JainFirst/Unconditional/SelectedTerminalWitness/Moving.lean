module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Paper
public import JainFirst.Unconditional.RelativeParameterRegularity.Selected
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact

/-! Select both moving directions and one common relative parameter on all proper stages. -/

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
variable (W : NativeCylindricalTestWindow hR) {δ : ℝ}
    (S : RetainedSelectionWindows hQ W p δ)
    (b : Finset E → HilbertParameters)
    (hStage : ∀ s, SelectedStageParameterRegular hQ W S s (b s))
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)

local notation "Stages" => {s : Finset E // edge ∉ s}
local notation "Cyl" s:max => retainedData hQ W p s (b s)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "fam" s:max d:max => NativeCylindricalSelectedComparison.Family G φ edge
  hRef Up hUp hR WB s a (Cyl s) d
local notation "cylChord" s:max => HamiltonianChord (Cyl s)
  (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a false chordStart)
  (upperBrane edge hR s).support

include hStage hWeight in
theorem moving_choices :
    ∃ (K : ∀ t : Stages, ∀ d : Bool, fam t.val d)
      (v : Stages → Bool → HilbertParameters) (z : HilbertParameters × HilbertParameters),
    ∀ t : Stages,
      (∀ d, SelectedMovingFamilyRegularWithGeometry hQ W t.val p (b t.val) (K t d) δ (v t d)) ∧
      ∀ i o : cylChord t.val, MovingFibreRegular hQ W t.val p (b t.val) (K t false) (K t true)
        (v t false) (v t true) (input := i) (output := o) S (hStage t.val)
        (fun _ ↦ t.property) hWeight.1.1.1 (hWeight.2.2.2.2.2.1 t.val)
        (hWeight.2.2.2.2.2.2.1 t.val t.property) z := by
  let K := fun (t : Stages) (d : Bool) ↦
    Classical.choice (exists_retained_family hQ W t.val p (b t.val) d)
  have pick (t : Stages) (d : Bool) : ∃ v,
      SelectedMovingFamilyRegularWithGeometry hQ W t.val p (b t.val) (K t d) δ v :=
    (dense_of_mem_residual (residual_SelectedMovingFamilyRegularWithGeometry hQ W t.val p (b t.val)
      axes F aL hWeight t.property (K t d))).nonempty
  choose v hv using pick
  obtain ⟨z,_,hz⟩ := exists_regular_moving_parameter hQ W p b K v S
    (fun t ↦ hStage t.val) hWeight.1.1.1
    (fun t ↦ hWeight.2.2.2.2.2.1 t.val)
    (fun t ↦ hWeight.2.2.2.2.2.2.1 t.val t.property) (ρ := 1) one_pos
  exact ⟨K,v,z,fun t ↦ ⟨hv t,fun i o ↦ hz ⟨t,false,i,o⟩⟩⟩

end JainFirst.Unconditional.SelectedTerminalWitness
