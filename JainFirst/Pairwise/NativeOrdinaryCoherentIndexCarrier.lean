module

public import JainFirst.Pairwise.NativeOrdinaryCoherentIndex
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketIsolatedIndex
public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Index two on the complete original rigid-pair carrier

Both representatives of every original broken configuration are isolated
in the full native translation quotients.  Their indices are therefore one
at the same retained sections, including the original product choice `Q`
at the base.  This removes the component-index premises from the coherent
family consumer, without narrowing the carrier or selecting new charts.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
  JainFirst.Unconditional.StageGluing.BaseCorrection
open NativeBaseStage NativeBaseStageRelativeEnergyMaslov NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentCarrierIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Isolation in the original native quotient forces index one for the
same full retained operator at ANY stage.  The base branch retains Q and
uses the original local packet, not an arbitrary new realized chart. -/
theorem retainedIndex_eq_one_of_isolated
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {stage : Finset E} {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) (hn : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (P.data stage) input output ⟨u, hn⟩} :
      Set (StripModuli input output))) :
    retainedIndex G φ F aL P hw Q u = 1 := by
  by_cases hs : stage = ∅
  · subst stage
    rw [retainedIndex_base]
    exact (RetainedBaseProductChoice.isolated_index_one_of_originalLocalPacket
      G φ F aL P hPacket (Q input output u) hn hIso).2
  · rw [retainedIndex_proper G φ F aL P hw Q hs]
    exact selectedStage_index_one_of_isolated G φ P hw hs u hn
      (hRegular stage hs input output u) hIso

omit [DecidableEq V] in
private theorem left_isolated (b : AllStageBrokenConfigurations G φ P) :
    IsOpen ({stripPoint (P.data b.stage) b.middle b.output b.left} :
      Set (StripModuli b.middle b.output)) := by
  cases b with
  | inl b =>
      change IsOpen ({stripPoint (P.data b.1.val) b.2.2.2.1 b.2.2.1 b.leftRepresentative} : Set _)
      rw [b.leftRepresentative_point]
      exact b.2.2.2.2.1.property
  | inr b =>
      change IsOpen ({(Quotient.mk _ (Quotient.out b.2.2.2.1.val) :
        StripModuli b.2.2.1 b.2.1)} : Set _)
      rw [Quotient.out_eq]
      exact b.2.2.2.1.property

omit [DecidableEq V] in
private theorem right_isolated (b : AllStageBrokenConfigurations G φ P) :
    IsOpen ({stripPoint (P.data b.stage) b.input b.middle b.right} :
      Set (StripModuli b.input b.middle)) := by
  cases b with
  | inl b =>
      change IsOpen ({stripPoint (P.data b.1.val) b.2.1 b.2.2.2.1 b.rightRepresentative} : Set _)
      rw [b.rightRepresentative_point]
      exact b.2.2.2.2.2.property
  | inr b =>
      change IsOpen ({(Quotient.mk _ (Quotient.out b.2.2.2.2.val) :
        StripModuli b.1 b.2.2.1)} : Set _)
      rw [Quotient.out_eq]
      exact b.2.2.2.2.property

/-- Every fixed representative in the COMPLETE original carrier has
full index one on its retained section.  No index-one subcarrier is used. -/
theorem carrier_component_indices_one
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (b : AllStageBrokenConfigurations G φ P) :
    retainedIndex G φ F aL P hw Q b.left.val = 1 ∧
      retainedIndex G φ F aL P hw Q b.right.val = 1 :=
  ⟨retainedIndex_eq_one_of_isolated G φ F aL P hw hPacket hRegular Q b.left.val
    b.left.property (left_isolated G φ F aL P b),
   retainedIndex_eq_one_of_isolated G φ F aL P hw hPacket hRegular Q b.right.val
    b.right.property (right_isolated G φ F aL P b)⟩

/-- A single later neck gives index two for EVERY original carrier
member of this supplied family, at every stage including the base.  The
component indices and carrier finiteness are derived from the same packet.
Only the initially retained local relative-chain premise is supplied. -/
theorem exists_allStageIndexTwoNeck_of_originalLocalPacket
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        retainedIndex G φ F aL P hw Q (S.nativeStrip b R (hN.trans hR)) = 2 := by
  obtain ⟨N, hN, h⟩ :=
    exists_indexTwoNeck_of_originalLocalPacket G φ F aL P hw hPacket hRelative hRegular Q S
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  obtain ⟨hU, hV⟩ := carrier_component_indices_one G φ F aL P hw hPacket hRegular Q b
  exact h b R hR hU hV

/-- Direct downstream readout: the conclusion spells out the literal
full derivative in each summand of the original carrier.  It matches
native local-fullness and collar consumers without an auxiliary native
index choice or an equality of independently selected charts. -/
theorem exists_allStageFullDerivativeIndexTwoNeck_of_originalLocalPacket
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        match b with
        | .inl b =>
            (selectedSection G φ P hw b.1.property
              (S.nativeStrip (.inl b) R (hN.trans hR))).linearization.index = 2
        | .inr b =>
            (fderiv ℝ (Q b.1 b.2.1 (S.nativeStrip (.inr b) R (hN.trans hR))).chart.sectionMap
              (Q b.1 b.2.1 (S.nativeStrip (.inr b) R (hN.trans hR))).center).index = 2 := by
  obtain ⟨N, hN, h⟩ :=
    exists_allStageIndexTwoNeck_of_originalLocalPacket G φ F aL P hw hPacket hRelative hRegular Q S
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  have hIndex := h b R hR
  cases b with
  | inl b =>
      simpa only [retainedIndex_proper G φ F aL P hw Q b.1.property] using hIndex
  | inr b =>
      simpa only [retainedIndex_base, AllStageBrokenConfigurations.input,
        AllStageBrokenConfigurations.output] using hIndex

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
