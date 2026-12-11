module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity

/-!
# Realized original charts for the retained cylindrical members

The certified-to-native construction is applied to the single supplied
selection of both profiles.  Its output retains the original weight
certificate and the exact selected tube, section and state derivative.
Every complete pair of chords and every solution is included, at the empty
stage as well as every other proper stage.  The packet assembly calls the
original selector once and adds these witnesses to the unchanged tuple.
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

/-- Full-chord and all-solution regularity in a realized restriction of
each original certified section, for one supplied profile selection. -/
def RetainedProfileRegularInOriginalCharts
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ T hprofile p s b r η) (δ : ℝ) : Prop :=
  ∀ {input output : HamiltonianChord (retainedData hQ T p s b)
      (cobordismFixedBoundaryLower profile Lower)
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip (retainedData hQ T p s b) input output),
    LevelRegularInOriginalChart RD
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile)
      (upperEmbedding_range edge hR s) sel δ u

/-- The profile transfer retains its input selection at the same weight. -/
theorem retainedProfileRegularInOriginalCharts
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : RetainedMemberSelection hQ T hprofile p s b r η)
    (hReg : RetainedProfileRegular hQ T hprofile p s b sel δ) :
    RetainedProfileRegularInOriginalCharts hQ T hprofile p s b sel δ := by
  exact allStripsRegular_in_originalCharts RD
    (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ hprofile)
    (upperEmbedding_range edge hR s) sel
    (retainedData_hamiltonian_zero hQ T s p b) hReg

/-- Both profiles of the retained member have realized original regular
charts. Incoming is required at exactly the original proper stages. -/
def SelectedStageRegularInOriginalCharts {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  RetainedProfileRegularInOriginalCharts hQ T
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (S.outSelect s b) δ ∧
  ∀ hs : edge ∉ s, RetainedProfileRegularInOriginalCharts hQ T
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (S.inSelect s hs b) δ

/-- One supplied regular member yields the original-chart witnesses for
both profiles simultaneously. This also applies when `s = ∅`. -/
theorem selectedStageRegularInOriginalCharts {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageRegularInOriginalCharts hQ T S s b := by
  exact ⟨retainedProfileRegularInOriginalCharts hQ T _ p s b (S.outSelect s b) hReg.1,
    fun hs ↦ retainedProfileRegularInOriginalCharts hQ T _ p s b (S.inSelect s hs b) (hReg.2 hs)⟩

/-- The original one-time packet selection with its same weight, end
parameter, windows and member parameters, now retaining realized regular
charts for every full-chord strip at every stage, including the base. -/
theorem select_originalPacket_regularCylindricalMembers_originalCharts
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
            ∀ s, SelectedStageRegularInOriginalCharts hQ T S s (bStar s) := by
  obtain ⟨β,hβ,rate,hRate,δ,hδ,hδβ,F,aL,hPacket,hWeight,hStat,hCross,
      pStar,hpAllowed,hEnds,hDiagonal,S,bStar,hbStar,hAll⟩ :=
    select_originalPacket_and_regularCylindricalMembers hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β,hβ,rate,hRate,δ,hδ,hδβ,F,aL,hPacket,hWeight,hStat,hCross,
    pStar,hpAllowed,hEnds,hDiagonal,S,bStar,hbStar,hAll,
    fun s ↦ selectedStageRegularInOriginalCharts hQ T S s (bStar s) (hAll s)⟩

end JainFirst.Unconditional.RelativeIdentityRegularity
