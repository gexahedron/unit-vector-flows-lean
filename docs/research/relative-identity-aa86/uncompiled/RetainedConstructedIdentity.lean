module

public import JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection

/-!
# Constructed identity-face regularity for every retained native solution

Every native solution of the literal identity datum is read as the same
ordinary strip and receives the original retained cylindrical certificate.
The joint section is then constructed on that certificate's deterministic
radius restriction. Its actual identity state derivative is onto for every
relative parameter, both profiles, and every proper stage including empty.

The packet selector is invoked once. The entire original selection tuple,
common positive weight, complete ordered chords and selected complex
structure are retained. Stationary solutions are included.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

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
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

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

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Every native identity solution receives an actual constructed regular
joint section. The same C retains its original weight certificate. -/
def RetainedProfileConstructedIdentity
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ T hprofile p s b r η) (δ : ℝ) : Prop :=
  ∀ {input output : HamiltonianChord (retainedData hQ T p s b)
      (cobordismFixedBoundaryLower profile Lower)
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : ContinuationStrip (ContinuationData.ofStripData (retainedData hQ T p s b))
      (fun _ ↦ cobordismFixedBoundaryLower profile Lower)
      (fun _ ↦ cobordismFixedBoundaryUpper hR (remainingStage edge s))
      input.val output.val),
    LevelConstructedIdentityFaceRegularity RD
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile)
      (upperEmbedding_range edge hR s) sel δ (identityToStrip u)

/-- Apply cylindrical all-strip regularity to the literal same-map ordinary
strip and construct the actual moving section on its certified tube. -/
theorem retainedProfileConstructedIdentity
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : RetainedMemberSelection hQ T hprofile p s b r η)
    (hReg : RetainedProfileRegular hQ T hprofile p s b sel δ) :
    RetainedProfileConstructedIdentity hQ T hprofile p s b sel δ := by
  intro input output u
  exact levelConstructedIdentityFaceRegularity_of_levelRegular RD
    (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ hprofile)
    (upperEmbedding_range edge hR s) sel
    (retainedData_hamiltonian_zero hQ T s p b) (identityToStrip u)
    (hReg.2.2 (identityToStrip u))

/-- The same member parameter supplies both original profile transfers. -/
def SelectedStageConstructedIdentity {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  RetainedProfileConstructedIdentity hQ T
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (S.outSelect s b) δ ∧
  ∀ hs : edge ∉ s, RetainedProfileConstructedIdentity hQ T
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (S.inSelect s hs b) δ

/-- Actual constructed identity-face regularity for every proper stage,
including empty, at the same supplied regular cylindrical member. -/
theorem selectedStageConstructedIdentity {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageConstructedIdentity hQ T S s b := by
  exact ⟨retainedProfileConstructedIdentity hQ T _ p s b (S.outSelect s b) hReg.1,
    fun hs ↦ retainedProfileConstructedIdentity hQ T _ p s b (S.inSelect s hs b) (hReg.2 hs)⟩

/-- The complete original packet tuple with actual constructed joint
identity sections and onto state derivatives for all native solutions.
Only one original packet/member selection is performed. -/
theorem select_originalPacket_regularCylindricalMembers_constructedIdentity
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
            ∀ s, SelectedStageConstructedIdentity hQ T S s (bStar s) := by
  obtain ⟨β,hβ,rate,hRate,δ,hδ,hδβ,F,aL,hPacket,hWeight,hStat,hCross,
      pStar,hpAllowed,hEnds,hDiagonal,S,bStar,hbStar,hAll⟩ :=
    select_originalPacket_and_regularCylindricalMembers hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β,hβ,rate,hRate,δ,hδ,hδβ,F,aL,hPacket,hWeight,hStat,hCross,
    pStar,hpAllowed,hEnds,hDiagonal,S,bStar,hbStar,hAll,
    fun s ↦ selectedStageConstructedIdentity hQ T S s (bStar s) (hAll s)⟩

end JainFirst.Unconditional.RelativeIdentityRegularity
