module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Edge
public import JainFirst.Unconditional.OrdinaryStage.Main

/-! Take a common bound for every edge and every incidence order before choosing the local member. -/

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
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]

local notation "𝒪" => orders G φ
local notation "Idx" => Option (V × Bool)

variable (W : NativeCylindricalTestWindow hR) (axes : Option (V × Bool) → Dart E → Vec3)
    {ε η : ℝ}

def Ordinary (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters) (δ : ℝ) : Prop :=
  ∃ P : ∀ j, OrdinaryStageFamily G (𝒪 j) (axes j) F aL,
    ∀ j, ∃ hw : StageWeight G (𝒪 j) (P j) δ,
      AllStripsRegular G (𝒪 j) (P j) hw

theorem ordinary_cap (hne : Nonempty E)
    (hg : ∀ j, GenericHeightAxes G (𝒪 j) (axes j)) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        Ordinary G φ axes F aL δ := by
  choose c hc using fun j ↦ heightWeightCap_exists G (𝒪 j) (hg j)
  obtain ⟨β,hβ,hl⟩ := finite_cap c (fun j ↦ (hc j).1)
  refine ⟨β,hβ,?_⟩
  intro δ hδ hsmall F aL
  have pick (j : Idx) : ∃ P : OrdinaryStageFamily G (𝒪 j) (axes j) F aL,
      ∃ hw : StageWeight G (𝒪 j) P δ, AllStripsRegular G (𝒪 j) P hw := by
    obtain ⟨P₀⟩ := ordinaryStageFamilyNonempty G (𝒪 j) hne (axes j) (hg j) F aL hε hπ
    have hw (P : OrdinaryStageFamily G (𝒪 j) (axes j) F aL) :=
      stageWeight_of_cap G (𝒪 j) (hc j) hδ (hsmall.trans (hl j)) P
    obtain ⟨P,_,hreg⟩ := mixedRegularityAll G (𝒪 j) (axes j) (hg j) F aL δ hw P₀
    exact ⟨P,hw P,hreg (hw P)⟩
  choose P hP using pick
  exact ⟨P,hP⟩

theorem joint_cap (hne : Nonempty E)
    (hg : ∀ j, GenericHeightAxes G (𝒪 j) (axes j))
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (ha : ∀ e : E, ∃ a : Dart E → Vec3, EndHeight G φ e hR η a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        δ < 1 ∧ Ordinary G φ axes F aL δ ∧
        ∀ e, ChosenEdge G φ e W axes F aL δ η := by
  obtain ⟨b,hb,hord⟩ := ordinary_cap G φ axes hne hg hε hπ
  choose a height using ha
  choose c hc h using fun e ↦ edge_cap G φ e W axes hg hε hπ (height e)
  obtain ⟨γ,hγ,hl⟩ := finite_cap c hc
  refine ⟨min 1 (min b γ),lt_min one_pos (lt_min hb hγ),?_⟩
  intro δ hδ hs F aL
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact ⟨h₁,hord δ hδ h₃ F aL,fun e ↦ h e δ hδ (h₄.trans (hl e)) F aL⟩

end JainFirst.Unconditional.SelectedGraphIntersection
