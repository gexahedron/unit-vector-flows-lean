module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphSignedWitness
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedSignedCompact
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGradientConcentration
public import JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
public import JainFirst.Pairwise.NativeCylindricalProfileMassSelected
public import JainFirst.Pairwise.NativeCylindricalBrokenRetained
import all JainFirst.Pairwise.NativeCylindricalTestConfiguration
import all JainFirst.Pairwise.NativeCylindricalTestProfiles

/-! The exact original graph-selected incoming index-two quotient,
including its genuine closed gluing collars and exhaustive broken faces. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalFactor
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
  JainFirst.Pairwise.NativeCylindricalProfileMassSelected
  JainFirst.Pairwise.NativeCylindricalBroken
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.Confined
  StripCompactness
  JainFirst.Unconditional.CrossBlock.RetainedMember JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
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

local notation "Lower" => compactSupport edge (originalMovedLower G hRef Up hUp a)
set_option quotPrecheck false in
local notation "L₀" => cobordismFixedBoundaryLower (WB).incomingProfile Lower
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
set_option quotPrecheck false in
local notation "hprofile" => contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
local notation "j₀" => lowerEmbedding G φ edge P₀ hprofile
local notation "j₁" s:max => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge P₀ hprofile
local notation "hRange₁" s:max => upperEmbedding_range edge hR s

/-- All distinct exterior incoming chords, at the exact original selection. -/
def SelectedIncomingCompactification {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {input output : HamiltonianChord (retainedData hQ T p s b) L₀ (L₁ s)},
    input ≠ output →
      (∀ u : ℕ → Strip (retainedData hQ T p s b) input output,
        (∀ n, levelIndex RD j₀ (j₁ s) hRange₀ (hRange₁ s) (S.inSelect s hs b) (u n) = 2) →
          ∃ C : ℝ, ∀ n z, z ∈ complexStrip →
            ‖fderivWithin ℝ (cobordismFixedBoundary_fullAmbientInclusion RD ∘ (u n).complexMap)
              complexStrip z‖ ≤ C) ∧
      SelectedCylindricalIndexTwoCompactificationAt RD j₀ (j₁ s) hRange₀ (hRange₁ s)
        (S.inSelect s hs b) input output

theorem selectedIncomingCompactification_of_signed {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b)
    (hSigned : edge ∉ s → RetainedIncomingPhysicalEnds hQ T s p b δ) :
    SelectedIncomingCompactification hQ T S s b := by
  intro hs input output hEnds
  let A := retainedData hQ T p s b
  let selection : RetainedMemberSelection hQ T hprofile p s b
      (S.inRadius s hs) (S.inLimit s hs) := S.inSelect s hs b
  have hC₀ : IsClosed L₀ :=
    Eq.mp (congrArg IsClosed hRange₀)
      (lowerEmbedding_isProperMap G φ edge P₀ hprofile).isClosedMap.isClosed_range
  have hC₁ : IsClosed (L₁ s) :=
    Eq.mp (congrArg IsClosed (hRange₁ s))
      (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  have hPL : range (movedLowerEmbedding G φ edge (P₀)) = Lower := by
    rw [originalMovedLower_eq_finalLower G hRef Up hUp a (∅, false)]
    simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      movedLowerParam_range G φ edge (P₀)
  have hQL : range (remainingEmbedding edge s) = remainingStage edge s := by
    simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      remainingParam_range edge s
  have hClosedP := movedLowerEmbedding_range_isClosed G φ edge (P₀)
  have hLagP := (movedLowerParam_isLagrangian G φ edge (P₀)).isLagrangianMap
  have hCost : FrozenBubbleCost RD A L₀ (L₁ s) := by
    have h := frozenBubbleCost_literal RD hR (Fact.out (p := R < 1 / 8)) hprofile
      (movedLowerEmbedding G φ edge (P₀)) hClosedP
      (by simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLagP)
      (remainingEmbedding edge s)
      (movedLower_factorEvenPeriods G φ edge (P₀))
      (remaining_factorEvenPeriods edge s) A
    simpa only [hPL, hQL, NativeCylindricalTestWindow.incomingProfile, cylindricalTestIncomingProfile] using h
  refine ⟨?_, ?_⟩
  · intro u hTwo
    exact selected_indexTwo_uniform_physical_gradient RD j₀ (j₁ s) hRange₀ (hRange₁ s)
      selection
      (retainedData_incoming_relativeChainEnergyIndex hQ T s p b hs selection)
      (retainedData_incoming_profileBubbleMass hQ T s p b selection hs) (hReg.2 hs)
      (lowerEmbedding_isLagrangian G φ edge P₀ hprofile)
      (upperEmbedding_isLagrangian edge hR s) hC₀ hC₁
      (retainedData_hamiltonian_zero hQ T s p b)
      (isCompact_nativeCompactWindow RD WB) hEnds u hTwo
      (fun n ↦ retained_incoming_range_subset hQ T s p b (u n))
  · exact compactification_of_selectedSignedPhysicalEnds RD j₀ (j₁ s) hRange₀ (hRange₁ s) selection
      (retainedData_incoming_relativeChainEnergyIndex hQ T s p b hs selection)
      (retainedData_incoming_profileBubbleMass hQ T s p b selection hs) hCost
      (isCompact_nativeCompactWindow RD WB)
      (fun z ↦ retained_incoming_range_subset hQ T s p b z)
      (retainedData_incoming_chords_finite hQ T s p b hs) hC₀ hC₁
      (retainedData_hamiltonian_zero hQ T s p b) (S.inLimit_le s hs) (hReg.2 hs)
      (lowerEmbedding_isLagrangian G φ edge P₀ hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun _ x y hx hy ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef Up hUp a
        (retained_seed_endpoints hQ) s hs x y (hx.trans hy.symm))
      (hSigned hs) hEnds

/-- Original selection plus compactification of the actual selected incoming
index-two moduli. Neither the original packet nor any member is chosen again. -/
theorem select_originalPacket_regularCylindricalMembers_compactification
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
            (∀ s, SelectedStageProfileConcentrationEmpty hQ T S s (bStar s)) ∧
            ∀ s, SelectedIncomingCompactification hQ T S s (bStar s) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
      pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll, hSigned⟩ :=
    select_originalPacket_and_regularCylindricalMembers_with_signedIncoming hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll,
    (fun s ↦ selectedStageCrossIncomingNoConcentration hQ T S s (bStar s) (hAll s)),
    (fun s ↦ selectedStageProfileConcentrationEmpty hQ T S s (bStar s) (hAll s)),
    fun s ↦ selectedIncomingCompactification_of_signed hQ T S s (bStar s) (hAll s) (hSigned s)⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedIncomingCompactification_of_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedIncomingCompactification_of_signed

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.select_originalPacket_regularCylindricalMembers_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.select_originalPacket_regularCylindricalMembers_compactification
