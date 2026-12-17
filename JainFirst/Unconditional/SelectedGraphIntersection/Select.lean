module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Obstruction
public import JainFirst.Pairwise.VertexInvariantQuadratic
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Combine the common geometric bounds before selecting the one local family. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedGraphIntersection

open FirstTorusOrder JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Pairwise.TrineAmbient JainFirst.Floer.SplitProduct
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

open JainFirst.Pairwise.GenericCirculation

def SelectsLocal : Prop :=
  ∀ ε : ℝ, ∀ (hε : 0 < ε) (hπ : ε < Real.pi) (β : ℝ), 0 < β →
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        ∀ [_rigid : ∀ i o : HamiltonianChord (F.data aL)
            (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true),
            Fintype (IsolatedStrip i o)],
          ∃ c d : Fin 3 → ZMod 2, ∀ (k : Type) [Field k] [CharP k 2] (x : Fin 3 → kˣ),
            diagonal F aL x = VertexQuadratic.sixTerms c d (x 0 : k) (x 1) (x 2)

include φ in
theorem with_selection (e : E) (hb : G.Bridgeless) (select : SelectsLocal) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  let R : ℝ := 1 / 16
  have hR : 0 < R := by norm_num [R]
  let _ : Fact (R < 1 / 8) := ⟨by norm_num [R]⟩
  obtain ⟨W,_⟩ := exists_nativeCylindricalTestConfiguration hR (by norm_num [R])
  obtain ⟨η,hη,hs⟩ := simultaneous G φ
  obtain ⟨ε,hε,hπ,ht,ha⟩ := heights G φ hR hη
  have chooseAxes (j : Option (V × Bool)) :
      ∃ ax : Dart E → Vec3, GenericHeightAxes G (orders G φ j) ax :=
    existsGenericHeightAxes G (orders G φ j)
  choose ax hg using chooseAxes
  obtain ⟨β,hβ,hc⟩ := joint_cap G φ W ax ⟨e⟩ hg hε hπ ha
  obtain ⟨rate,_,δ,hδ,hl,F,aL,hp,six⟩ := select ε hε hπ β hβ
  obtain ⟨h₁,hP,he⟩ := hc δ hδ hl F aL
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rigid,_⟩ := id hp
  obtain ⟨c,d,hc⟩ := @six rigid
  exact with_polynomial G φ W ax hb e hp hs ht h₁ hP he ⟨c,d,hc (Coeff E)⟩

end JainFirst.Unconditional.SelectedGraphIntersection
