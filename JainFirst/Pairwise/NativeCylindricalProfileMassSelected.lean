module

public import JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
public import JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration

/-!
# No concentration on the original selected cylindrical members

Call the original complete packet/member selector once. Keep its exact
`β`, `rate`, positive weight `δ`, local family `F`, parameter `aL`, regular
end tuple `pStar`, native selection windows `S` and stage parameters `bStar`.
At each required incoming stage, the selection is literally
`S.inSelect s hs (bStar s)` and regularity comes from that same selector.

A concentrating full-index-two cross-block sequence would supply one
retained matched native profile chain. Its actual total full index is at
most zero by its original `2π` budget and the proved energy–index identity,
and positive by regularity and its distinct original exterior chords.
Both inequalities concern the SAME chain. Every supplied original selected
profile also has empty concentration set, including after its own actual
longitudinal recentering.

The closing selector theorem has no independent energy–index, mass or
regularity premise. This is a fixed-member concentration exclusion, not a
construction of the full broken compactification, gluing or its collars.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalProfileMassSelected

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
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
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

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
local notation "Lower" => compactSupport edge (originalMovedLower G hRef Up hUp a)
local notation "L₀" => cobordismFixedBoundaryLower
  (NativeCylindricalTestWindow.incomingProfile WB) Lower
local notation "hprofile" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (-(NativeCylindricalTestWindow.C WB) - 2)
local notation "j₀" => lowerEmbedding G φ edge P₀ hprofile
local notation "hRange₀" => lowerEmbedding_range G φ edge P₀ hprofile
local notation "ambient" => cobordismFixedBoundary_fullAmbientInclusion RD

local instance selectedProfileMassExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance selectedProfileMassTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance selectedProfileMassTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- No original energy concentration for any actual full-index-two
cross-incoming sequence of this exact member and the incoming selection
of its retained windows. Its entire original chord paths are retained. -/
def SelectedStageCrossIncomingNoConcentration {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {input output : HamiltonianChord (retainedData hQ T p s b)
      L₀ (cobordismFixedBoundaryUpper hR (remainingStage edge s))},
    CrossIncomingEnds WB input output →
    ∀ u : ℕ → Strip (retainedData hQ T p s b) input output,
      (∀ n, levelIndex RD j₀ (upperEmbedding edge hR s) hRange₀
        (upperEmbedding_range edge hR s) (S.inSelect s hs b) (u n) = 2) →
      ¬ Concentrates RD u

/-- Every supplied profile of the same original full-index-two
cross-incoming sequence, read in the actual full ambient embedding, has
empty concentration set at its supplied longitudinal centers and cost. -/
def SelectedStageProfileConcentrationEmpty {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {input output : HamiltonianChord (retainedData hQ T p s b)
      L₀ (cobordismFixedBoundaryUpper hR (remainingStage edge s))},
    CrossIncomingEnds WB input output →
    ∀ u : ℕ → Strip (retainedData hQ T p s b) input output,
      (∀ n, levelIndex RD j₀ (upperEmbedding edge hR s) hRange₀
        (upperEmbedding_range edge hR s) (S.inSelect s hs b) (u n) = 2) →
      ∀ {centers : ℕ → ℝ} {cost : ℝ}, 0 < cost →
        ∀ profile : ConfinedSelectedStripProfile ambient u centers cost,
          profile.concentration = ∅

/-- At a regular parameter already supplied by the original selector,
the SAME retained chain has incompatible nonpositive and positive full
indices. No auxiliary mass or energy–index proposition is assumed. -/
theorem selectedStageCrossIncomingNoConcentration {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageCrossIncomingNoConcentration hQ T S s b := by
  intro hs input output hCross u hTwo hConc
  obtain ⟨ψ, _, c, _, hNonpos⟩ :=
    NativeCylindricalProfileMassUnconditional.retainedData_incoming_retainedChain_indexNonpos
      hQ T s p b (S.inSelect s hs b) hs u hTwo hConc
  have hPositive := chainIndex_pos RD j₀ (upperEmbedding edge hR s) hRange₀
    (upperEmbedding_range edge hR s) (S.inSelect s hs b)
    (hRegular.2 hs) hCross.ne c.toMatchedChain
  exact (not_lt_of_ge hNonpos) hPositive

/-- Keep each supplied original selected profile and its own centers.
The existing shifted-sequence theorem uses the same member's proved
energy–index identity and mass budget, at the same retained weight. -/
theorem selectedStageProfileConcentrationEmpty {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageProfileConcentrationEmpty hQ T S s b := by
  intro hs input output hCross u hTwo centers cost hCost profile
  exact NativeCylindricalBroken.crossIncoming_profile_concentration_empty RD
    j₀ (upperEmbedding edge hR s) hRange₀ (upperEmbedding_range edge hR s)
    (S.inSelect s hs b) WB
    (RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ T s p b hs (S.inSelect s hs b))
    (NativeCylindricalProfileMassUnconditional.retainedData_incoming_profileBubbleMass
      hQ T s p b (S.inSelect s hs b) hs)
    (hRegular.2 hs) hCross u hTwo hCost profile

/-- **Select the original packet once and exclude cross-block concentration.**
Every field of the original complete selector is preserved, including
its original positive weight, full end tuple, exact section-selection
windows and one common parameter for both profiles at every stage.
The added conclusions hold for those same witnesses and supplied original
profiles. No energy–index, mass or regularity premise is added. -/
theorem select_originalPacket_regularCylindricalMembers_noConcentration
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
            (∀ s, SelectedStageCrossIncomingNoConcentration hQ T S s (bStar s)) ∧
            ∀ s, SelectedStageProfileConcentrationEmpty hQ T S s (bStar s) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
      pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll⟩ :=
    select_originalPacket_and_regularCylindricalMembers hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll,
    fun s ↦ selectedStageCrossIncomingNoConcentration hQ T S s (bStar s) (hAll s),
    fun s ↦ selectedStageProfileConcentrationEmpty hQ T S s (bStar s) (hAll s)⟩

end JainFirst.Pairwise.NativeCylindricalProfileMassSelected
