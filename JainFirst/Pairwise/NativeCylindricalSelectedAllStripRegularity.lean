module

public import JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Main

/-!
# Select one fully regular original cylindrical member at each stage

The initial cap is the minimum of the exact end-family/diagonal cap and
the separately proved stationary/cross cap. The original packet selector
is called once, below this minimum. After this one weight is retained, an
end parameter is taken from the original end-tuple residual set, and
native section selections are taken from the already retained joint
windows, before choosing the cylindrical parameters.

At each proper stage the outgoing and incoming residual sets are
intersected before taking one parameter. Thus both profiles really use
the same member. The member parameters can be required to lie in
arbitrary prescribed nonempty open sets. There is no comparison-homotopy
or change to the original strips or charts.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity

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
  JainFirst.Unconditional
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The two original native certified selections, fixed before choosing any
cylindrical parameter. Incoming is required only when `edge ∉ s`. -/
structure RetainedSelectionWindows (p : HilbertParameters) (δ : ℝ) where
  outRadius : Finset E → ℝ
  outLimit : Finset E → ℝ
  outRadius_pos : ∀ s, 0 < outRadius s
  outLimit_pos : ∀ s, 0 < outLimit s
  outWindow : ∀ s, δ < outLimit s
  outLimit_le : ∀ s, outLimit s ≤ outRadius s
  outSelect : ∀ s : Finset E, RetainedMemberSelections hQ T
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s (outRadius s) (outLimit s)
  inRadius : ∀ s : Finset E, edge ∉ s → ℝ
  inLimit : ∀ s : Finset E, edge ∉ s → ℝ
  inRadius_pos : ∀ s hs, 0 < inRadius s hs
  inLimit_pos : ∀ s hs, 0 < inLimit s hs
  inWindow : ∀ s hs, δ < inLimit s hs
  inLimit_le : ∀ s hs, inLimit s hs ≤ inRadius s hs
  inSelect : ∀ (s : Finset E) (hs : edge ∉ s), RetainedMemberSelections hQ T
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s (inRadius s hs) (inLimit s hs)

/-- Extract the actual native selections from the original joint windows,
without altering either window bound or replacing `retainedData`. -/
theorem selectionWindows_of_jointWindowWeight {δ : ℝ}
    (hWindow : JointWindowWeight hQ T δ) (p : HilbertParameters) :
    Nonempty (RetainedSelectionWindows hQ T p δ) := by
  classical
  choose rOut hrOut ηOut hηOut hOut using hWindow.1
  choose rIn hrIn ηIn hηIn hIn using hWindow.2
  exact ⟨{
    outRadius := rOut
    outLimit := ηOut
    outRadius_pos := hrOut
    outLimit_pos := hηOut
    outWindow := fun s ↦ (hOut s).1
    outLimit_le := fun s ↦ (hOut s).2.1
    outSelect := fun s b {_ _} u ↦ Classical.choice ((hOut s).2.2 p b u)
    inRadius := rIn
    inLimit := ηIn
    inRadius_pos := hrIn
    inLimit_pos := hηIn
    inWindow := fun s hs ↦ (hIn s hs).1
    inLimit_le := fun s hs ↦ (hIn s hs).2.1
    inSelect := fun s hs b {_ _} u ↦ Classical.choice ((hIn s hs).2.2 p b u) }⟩

/-- The cross-block certified weighted regularity statement on the
literal retained member and its supplied selection at one profile. -/
abbrev RetainedProfileRegular {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ T hprofile p s b r η) (δ : ℝ) : Prop :=
  CrossBlock.AllStripsRegular RD
    (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ hprofile)
    (upperEmbedding_range edge hR s) sel δ

/-- The single parameter `b` qualifies on both profiles of this stage
when incoming is required. No incoming placeholder is chosen otherwise. -/
def SelectedStageParameterRegular {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  RetainedProfileRegular hQ T
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (S.outSelect s b) δ ∧
  ∀ hs : edge ∉ s, RetainedProfileRegular hQ T
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (S.inSelect s hs b) δ

/-- The aligned residual assembly on the retained weight and end tuple,
on every supplied actual selection whose window contains that weight. -/
theorem selectedStageParameterRegular_residual
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ} (hδ : 0 < δ)
    (hWeight : OriginalPacketCylindricalWeight hQ T axes F aL δ)
    (p : HilbertParameters)
    (hEnds : EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ)
    (hStat : RetainedStationaryRegularAt hQ T δ) (hCross : RetainedCrossRegularAt hQ T δ p)
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) :
    ∀ᶠ b in residual HilbertParameters, SelectedStageParameterRegular hQ T S s b := by
  rcases hWeight with ⟨_, _, _, _, _, _, _, _, hDiagonal, _, _⟩
  obtain ⟨hDiagOut, hDiagIn⟩ := hDiagonal p hEnds
  obtain ⟨hOut, hIn⟩ := retained_allStripsRegular_of_diagonal hQ T hδ p hStat hCross
    (fun s b {_ _} u hu ↦ hDiagOut s trivial b u hu) hDiagIn
  by_cases hs : edge ∉ s
  · filter_upwards [hOut s (S.outSelect s) (S.outWindow s),
      hIn s hs (S.inSelect s hs) (S.inWindow s hs)] with b hbOut hbIn
    exact ⟨hbOut, fun _ ↦ hbIn⟩
  · filter_upwards [hOut s (S.outSelect s) (S.outWindow s)] with b hbOut
    exact ⟨hbOut, fun he ↦ (hs he).elim⟩

/-- **Fixed-witness form of the all-strip selection.** For the already
retained `δ`, `p*` and member selections, select one `b*_s` per stage
for both profiles at once, in any prescribed nonempty open set. -/
theorem select_regularMembers_at_retainedWeight
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ} (hδ : 0 < δ)
    (hWeight : OriginalPacketCylindricalWeight hQ T axes F aL δ)
    (p : HilbertParameters)
    (hEnds : EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ)
    (hStat : RetainedStationaryRegularAt hQ T δ) (hCross : RetainedCrossRegularAt hQ T δ p)
    (S : RetainedSelectionWindows hQ T p δ)
    (allowed : Finset E → Set HilbertParameters)
    (hOpen : ∀ s, IsOpen (allowed s)) (hNe : ∀ s, (allowed s).Nonempty) :
    ∃ bStar : Finset E → HilbertParameters,
      (∀ s, bStar s ∈ allowed s) ∧
      ∀ s, SelectedStageParameterRegular hQ T S s (bStar s) := by
  classical
  have hEvery (s : Finset E) : ∃ b ∈ allowed s, SelectedStageParameterRegular hQ T S s b :=
    (dense_of_mem_residual
      (selectedStageParameterRegular_residual hQ T hδ hWeight p hEnds hStat hCross S s)
      ).inter_open_nonempty (allowed s) (hOpen s) (hNe s)
  choose bStar hbStar hReg using hEvery
  exact ⟨bStar, hbStar, hReg⟩

/-- Combine the existing end/diagonal and stationary/cross caps before
making any of the weight, packet, or parameter choices. -/
theorem exists_completeAllStripPickingCap
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalPacketCylindricalWeight hQ T axes F aL δ ∧
        RetainedStationaryRegularAt hQ T δ ∧
        ∀ p : HilbertParameters, RetainedCrossRegularAt hQ T δ p := by
  obtain ⟨βA, hβA, hA⟩ := exists_completeCylindricalWeightCap hQ T hU axes ha hε hπ
  obtain ⟨βS, hβS, hS⟩ := retained_stationary_and_cross_cap hQ T hU
  refine ⟨min βA βS, lt_min hβA hβS, fun δ hδ hδβ F aL ↦ ?_⟩
  exact ⟨hA δ hδ (hδβ.trans_le (min_le_left _ _)) F aL,
    hS δ hδ (hδβ.trans_le (min_le_right _ _))⟩

/-- Closing theorem for `cylindrical-test-curves--all-strip-regularity`.
Pick the original local packet exactly once below the full cap, then
one regular end tuple, then actual windows and selections, and finally
one regular cylindrical member per stage. The weight never changes. -/
theorem select_originalPacket_and_regularCylindricalMembers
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
            ∀ s, SelectedStageParameterRegular hQ T S s (bStar s) := by
  obtain ⟨β, hβ, hCap⟩ := exists_completeAllStripPickingCap hQ T hU axes ha hε hπ
  obtain ⟨rate, hRate, δ, hδ, hδβ, F, aL, hPacket⟩ := originalLocalPacket_selector ε hε hπ β hβ
  obtain ⟨hWeight, hStat, hCross⟩ := hCap δ hδ hδβ F aL
  have hEndRes := selectedDiagonalRegularity_residual hQ T hU hEsc hδ hWeight
  obtain ⟨pStar, hpAllowed, hEnds, hDiagonal⟩ :=
    (dense_of_mem_residual hEndRes).inter_open_nonempty endAllowed hEndOpen hEndNe
  obtain ⟨S⟩ := selectionWindows_of_jointWindowWeight hQ T hWeight.2.1 pStar
  obtain ⟨bStar, hbStar, hAll⟩ :=
    select_regularMembers_at_retainedWeight hQ T hδ hWeight pStar hEnds
      hStat (hCross pStar) S allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll⟩

end JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_regularMembers_at_retainedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_regularMembers_at_retainedWeight

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_originalPacket_and_regularCylindricalMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_originalPacket_and_regularCylindricalMembers
