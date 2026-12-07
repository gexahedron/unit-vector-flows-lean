module

public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsRetained
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity

/-!
# Broken-end class and weight laws for the original selected cylindrical members

Use the already selected positive weight, local packet, regular end tuple,
section-selection windows and one cylindrical parameter per stage. The
geometric two-level convergence predicate does not assume class conservation.
The retained-member theorem constructs that conservation for every prescribed
nonstationary pair, and hence the original inverse-circulation weight law.

The final theorem calls the original selector once. It introduces no independent
energy-index, bubble-mass, all-strip regularity, profile selection, center,
small-neck-mass, class-addition or weight-multiplication premise. Boundary
classification and collar construction remain their separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Gluing JainFirst.Pairwise.NativeCylindricalBroken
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

local instance selectedBrokenWeightExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance selectedBrokenWeightTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance selectedBrokenWeightTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "moved" => chordTimeOneHomeomorph P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "movedHomotopy" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "originalExponent" s:max => Characters.movingExponent G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)
local notation "originalWeight" s:max => Characters.movingWeight G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)

/-- The original class law at every prescribed two-level cross-incoming
geometric limit of this SAME retained member and section selection. -/
def SelectedStageBrokenClasses {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {input middle output : HamiltonianChord (retainedData hQ T p s b)
      L₀ (cobordismFixedBoundaryUpper hR (remainingStage edge s))},
    CrossIncomingEnds WB input output →
    ∀ w : ℕ → Strip (retainedData hQ T p s b) input output,
      (∀ n, levelIndex RD j₀ (upperEmbedding edge hR s) hRange₀
        (upperEmbedding_range edge hR s) (S.inSelect s hs b) (w n) = 2) →
      ∀ (u : Strip (retainedData hQ T p s b) middle output)
        (v : Strip (retainedData hQ T p s b) input middle),
        u.Nonstationary → v.Nonstationary →
        StripBrokenConverges (retainedData hQ T p s b) w u v →
        ∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass

/-- The original labelled quotient weights of the prescribed pair multiply.
Every original coefficient character is evaluated with its original inverse sign. -/
def SelectedStageBrokenWeights {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {input middle output : HamiltonianChord (retainedData hQ T p s b)
      L₀ (cobordismFixedBoundaryUpper hR (remainingStage edge s))},
    CrossIncomingEnds WB input output →
    ∀ w : ℕ → Strip (retainedData hQ T p s b) input output,
      (∀ n, levelIndex RD j₀ (upperEmbedding edge hR s) hRange₀
        (upperEmbedding_range edge hR s) (S.inSelect s hs b) (w n) = 2) →
      ∀ (u : Strip (retainedData hQ T p s b) middle output)
        (v : Strip (retainedData hQ T p s b) input middle)
        (hu : u.Nonstationary) (hv : v.Nonstationary),
        StripBrokenConverges (retainedData hQ T p s b) w u v →
        ∀ {K : Type} [Field K], ∀ f : E → Kˣ,
        ∃ hn : ∀ n, (w n).Nonstationary, ∀ᶠ n in atTop,
          originalWeight s f (NativeInterface.V2.stripPoint
            (retainedData hQ T p s b) input output ⟨w n, hn n⟩).polygonClass =
          originalWeight s f (NativeInterface.V2.stripPoint
            (retainedData hQ T p s b) middle output ⟨u, hu⟩).polygonClass *
          originalWeight s f (NativeInterface.V2.stripPoint
            (retainedData hQ T p s b) input middle ⟨v, hv⟩).polygonClass

/-- Attach the actual original regular parameter, without choosing a new
member, positive weight or local section selection. -/
theorem selectedStageBrokenClasses {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageBrokenClasses hQ T S s b := by
  intro hs input middle output hCross w hTwo u v hu hv hBroken
  exact retained_crossIncoming_polygonClass_of_stripBrokenConverges
    hQ T s p b (S.inSelect s hs b) hs (hRegular.2 hs)
    hCross w hTwo u v hu hv hBroken

/-- The original weighted quotient identity at that same selected parameter;
no separately assumed geometric conservation or coefficient law occurs. -/
theorem selectedStageBrokenWeights {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ T S s b) :
    SelectedStageBrokenWeights hQ T S s b := by
  intro hs input middle output hCross w hTwo u v hu hv hBroken K _ f
  exact retained_crossIncoming_original_weights_of_stripBrokenConverges
    hQ T s p b (S.inSelect s hs b) hs (hRegular.2 hs)
    hCross w hTwo u v hu hv hBroken f

/-- Select the original packet ONCE and derive both the class and original
weight laws for every prescribed geometric broken pair of its retained members.
All witnesses and every property of the original selector are preserved. -/
theorem select_originalPacket_regularCylindricalMembers_brokenWeights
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
            (∀ s, SelectedStageBrokenClasses hQ T S s (bStar s)) ∧
            ∀ s, SelectedStageBrokenWeights hQ T S s (bStar s) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
      pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll⟩ :=
    select_originalPacket_and_regularCylindricalMembers hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll,
    fun s ↦ selectedStageBrokenClasses hQ T S s (bStar s) (hAll s),
    fun s ↦ selectedStageBrokenWeights hQ T S s (bStar s) (hAll s)⟩

end JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
