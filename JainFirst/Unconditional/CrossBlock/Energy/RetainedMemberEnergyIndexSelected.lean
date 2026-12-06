module

public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity

/-!
# The chain energy–index identity on the selected regular cylindrical members

Blueprint action `cross-block-bubbles--relative-chain-energy-index`, on the members selected by
`select_originalPacket_and_regularCylindricalMembers` (`cylindrical-test-curves--all-strip-regularity`), with the
manuscript references `hRef = productStructure_compatible`, `upper = manuscriptUpper hR edge`.

* `SelectedStageEnergyIndex hQ T S s b`: mirroring `SelectedStageParameterRegular`, the energy–index identity for
  the outgoing selection `S.outSelect s b` and, for every `hs : edge ∉ s`, the incoming selection
  `S.inSelect s hs b` of the retained selection windows `S`.
* `selectedStageEnergyIndex`: it holds for every `S`, every stage `s` and every parameter `b`
  (`retainedData_outgoing_relativeChainEnergyIndex`, `retainedData_incoming_relativeChainEnergyIndex`).
* `select_originalPacket_regularCylindricalMembers_energyIndex`: the statement of
  `select_originalPacket_and_regularCylindricalMembers` with one more conjunct, the energy–index identity for the
  SAME selection windows `S` and the SAME selected parameters `bStar s`. It is one call of the existing theorem;
  nothing is selected again.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.CrossBlock.RetainedMember

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CrossBlock

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "RD" => RemainingDart edge
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

local instance retainedMemberSelectedExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance retainedMemberSelectedTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance retainedMemberSelectedTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The energy–index identity on both profiles of one stage, for the selections of the retained selection windows
`S` at the parameter `b`: the outgoing selection `S.outSelect s b`, and the incoming selection `S.inSelect s hs b`
whenever `hs : edge ∉ s`. Mirrors `SelectedStageParameterRegular`. -/
def SelectedStageEnergyIndex {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  RelativeChainEnergyIndex RD
    (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding_range edge hR s) (S.outSelect s b) ∧
  ∀ hs : edge ∉ s, RelativeChainEnergyIndex RD
    (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_range edge hR s) (S.inSelect s hs b)

/-- **The energy–index identity for every retained selection window, stage and parameter.** -/
theorem selectedStageEnergyIndex {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) :
    SelectedStageEnergyIndex hQ T S s b := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · intro input output u c
    exact retainedData_outgoing_relativeChainEnergyIndex hQ T s p b (S.outSelect s b) u c
  · intro input output u c
    exact retainedData_incoming_relativeChainEnergyIndex hQ T s p b hs (S.inSelect s hs b) u c

/-- **All-strip regularity and the energy–index identity on the same selected members.** The statement of
`select_originalPacket_and_regularCylindricalMembers` with one more conjunct: for the SAME retained selection
windows `S` and the SAME selected parameters `bStar s`, the energy–index identity holds at every stage, on the
outgoing profile and, for `edge ∉ s`, on the incoming profile. One call of the existing selection theorem. -/
theorem select_originalPacket_regularCylindricalMembers_energyIndex
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (endAllowed : Set HilbertParameters)
    (hEndOpen : IsOpen endAllowed) (hEndNe : endAllowed.Nonempty)
    (allowed : Finset E → Set HilbertParameters)
    (hOpen : ∀ s, IsOpen (allowed s)) (hNe : ∀ s, (allowed s).Nonempty) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ ∧
        RetainedStationaryRegularAt hQ T δ ∧
        (∀ p : HilbertParameters, RetainedCrossRegularAt hQ T δ p) ∧
        ∃ pStar ∈ endAllowed,
          EndTupleRegular G φ edge hRef Up hUp hR a U Q pStar δ ∧
          SelectedDiagonalLevelRegularAt hQ T pStar δ ∧
          ∃ (S : RetainedSelectionWindows hQ T pStar δ) (bStar : Finset E → HilbertParameters),
            (∀ s, bStar s ∈ allowed s) ∧
            (∀ s, SelectedStageParameterRegular hQ T S s (bStar s)) ∧
            ∀ s, SelectedStageEnergyIndex hQ T S s (bStar s) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
      pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll⟩ :=
    select_originalPacket_and_regularCylindricalMembers hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll,
    fun s ↦ selectedStageEnergyIndex hQ T S s (bStar s)⟩

end JainFirst.Unconditional.CrossBlock.RetainedMember
