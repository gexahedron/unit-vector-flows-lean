module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Picked
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Use every order at the same end parameter and with the same bound on the auxiliary chords. -/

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

local notation "Pt" => (Dart E → UnitSphere)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "𝒪" => orders G φ
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "bound" Q:max => Nat.card (HamiltonianChord Q G.vertexConstraint
  (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V


local notation "Idx" => Option (V × Bool)
variable (W : NativeCylindricalTestWindow hR) (axes : Option (V × Bool) → Dart E → Vec3)
    {ε η : ℝ}

def ChosenEdge (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (δ η : ℝ) : Prop :=
  ∃ (a : Dart E → Vec3) (U : Set Pt) (Q : EndFamily hRef Up hUp a U) (p : HilbertParameters),
    Small η a ∧ (bound (Q.data p (∅,false))) ∧
    ∀ j, Picked G (𝒪 j) edge Q W p (axes j) F aL δ

theorem finite_cap {J : Type} [Finite J] (b : J → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ β > (0 : ℝ), ∀ j, β < b j := by
  have he : ∀ᶠ β in 𝓝 0, ∀ j, β < b j :=
    Filter.eventually_all.mpr fun j ↦ eventually_lt_nhds (hb j)
  have hp : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem edge_cap
    (hg : ∀ j, GenericHeightAxes G (𝒪 j) (axes j))
    (hε : 0 < ε) (hπ : ε < Real.pi) {a : Dart E → Vec3}
    (ha : EndHeight G φ edge hR η a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        ChosenEdge G φ edge W axes F aL δ η := by
  obtain ⟨U,hU,β,hβ,Q,hQ,hselect⟩ :=
    common_regular_end_member G 𝒪 edge hR a ha.2.2 none (fun _ : Unit ↦ 1) (fun _ ↦ one_pos)
  choose c hc h using fun j ↦
    order_cap G (𝒪 j) edge W (hQ j) hU (axes j) (hg j) hε hπ
  obtain ⟨γ,hγ,hl⟩ := finite_cap c hc
  refine ⟨min β γ,lt_min hβ hγ,?_⟩
  intro δ hδ hsmall F aL
  obtain ⟨_,_,_,hp⟩ := hselect δ hδ (lt_min_iff.mp hsmall).1
  obtain ⟨p,_,hreg⟩ := hp 0 1 one_pos
  refine ⟨a,U,Q,p,ha.1,ha.2.1 _ ?_,?_⟩
  · intro t x
    rw [(hQ none p (∅,false)).1]
    rfl
  · exact fun j ↦ h j δ hδ (((lt_min_iff.mp hsmall).2).trans (hl j)) F aL p (hreg j)

end JainFirst.Unconditional.SelectedGraphIntersection
