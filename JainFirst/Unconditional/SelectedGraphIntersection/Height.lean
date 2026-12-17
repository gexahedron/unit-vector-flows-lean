module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Bounds
import all JainFirst.Pairwise.NearbyTransverseHeight
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Choose the local height and one nearby transverse height for each edge. -/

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
    (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Pt" => (Dart E → UnitSphere)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "𝒪" => orders G φ
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "bound" Q:max => Nat.card (HamiltonianChord Q G.vertexConstraint
  (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V

def EndHeight (η : ℝ) (a : Dart E → Vec3) : Prop :=
  Small η a ∧
  (∀ P : StripData (sphereProductForm (Dart E)),
    (∀ t x, P.hamiltonian (t,x) = sphereProductHeight a x) → bound P) ∧
  ∀ j (i : Finset E × Bool),
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef Up hUp a i) (vertexBraneParam G (𝒪 j))
      (nativeTraceEndStageParam hR small edge i)

theorem one_height {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 0, 0 < ε → ε < Real.pi →
      ∃ a : Dart E → Vec3, EndHeight G φ edge hR η a := by
  obtain ⟨U,hU,hz,hpick⟩ := exists_common_nearby_end_height G 𝒪 hR small edge
    (originalReference hRef Up hUp (∅,false))
  have hs := tiny_near_zero G φ hη
  have hc : ∀ᶠ ε in 𝓝 0, splitTorusAxes G φ ε ∈ U :=
    (JainFirst.Pairwise.tendsto_split_axes G φ) (hU.mem_nhds hz)
  filter_upwards [hs,hc] with ε hsmall hcenter
  intro hε hπ
  have hb := nearby_torus_chord_bound G φ (heightData ε) ε (heightData_hamiltonian ε) hε hπ
  have ht := (small_open η).mem_nhds (show Small η (splitTorusAxes G φ ε) from hsmall none)
  obtain ⟨a,⟨_,ha,hb'⟩,hE⟩ := hpick _ hcenter _ (inter_mem ht hb)
  exact ⟨a,ha,fun P hp ↦ (hb' P hp).2,fun j i ↦ hE j i (originalReference hRef Up hUp i)⟩

theorem heights {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi ∧ Tiny G φ η ε ∧
      ∀ e : E, ∃ a : Dart E → Vec3, EndHeight G φ e hR η a := by
  have he : ∀ᶠ ε in 𝓝 0, ∀ e : E, 0 < ε → ε < Real.pi →
      ∃ a : Dart E → Vec3, EndHeight G φ e hR η a :=
    Filter.eventually_all.mpr fun e ↦ one_height G φ e hR hη
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hπ,ht,ha⟩ := (hp.and (((eventually_lt_nhds Real.pi_pos).and
    ((tiny_near_zero G φ hη).and he)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,hπ,ht,fun e ↦ ha e hε hπ⟩

end JainFirst.Unconditional.SelectedGraphIntersection
