module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Joint
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Use the chosen ordinary families and the common end to compare the two adjacent orders. -/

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
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

local notation "Pt" => (Dart E → UnitSphere)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "𝒪" => orders G φ
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "bound" Q:max => Nat.card (HamiltonianChord Q G.vertexConstraint
  (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V


variable (W : NativeCylindricalTestWindow hR) {ε η δ : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

theorem prepare {axes : Dart E → Vec3} (P : OrdinaryStageFamily G φ axes F aL)
    (hw : StageWeight G φ P δ) (hg : AllStripsRegular G φ P hw)
    {p : HilbertParameters} (hp : Picked G φ edge Q W p axes F aL δ)
    (ht : Small η (splitTorusAxes G φ ε)) (ha : Small η a) :
    Prepared G φ edge Q p F aL δ η := by
  obtain ⟨hQ,hEnd,hWeight,S,b,hReg,_⟩ := hp
  refine ⟨hQ,axes,P,hw,W,S,b ∅,hg,hEnd,hWeight,hReg ∅,rfl,?_,?_⟩
  · exact fun t _ x ↦ ordinary_bound G φ P ht t x
  · intro t _ x
    change |(Q.data p (∅,false)).hamiltonian (t,x)| ≤ η
    rw [(hQ p (∅,false)).1]
    exact small_bound ha x

variable (axes : Option (V × Bool) → Dart E → Vec3)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    [rigid : ∀ i o : HamiltonianChord (F.data aL)
      (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true),
      Fintype (IsolatedStrip i o)]

theorem invariance
    [SimplyConnectedSpace (Dart E → UnitSphere)]
    (hp : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hs : Simultaneous G φ η) (ht : Tiny G φ η ε)
    (hP : Ordinary G φ axes F aL δ) (he : ChosenEdge G φ edge W axes F aL δ η)
    {k : Type} [Field k] [CharP k 2] (f : E → kˣ) :
    Invariant G φ F aL f := by
  obtain ⟨P,hP⟩ := hP
  obtain ⟨α,U₀,Q₀,p,ha,hn,hh⟩ := he
  refine selected_incidence_order G φ edge p hp hs (Q := Q₀) ?_ hn f
  intro j
  obtain ⟨hw,hreg⟩ := hP j
  exact prepare G (𝒪 j) edge W (P j) hw hreg (hh j) (ht j) ha

end JainFirst.Unconditional.SelectedGraphIntersection
