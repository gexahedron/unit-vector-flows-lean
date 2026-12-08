module

public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps
public import JainFirst.Pairwise.NativeAllStageRetainedConservation
public import JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

/-!
# One original ordinary packet under the local-S compactness caps

`RetainedSelection` retains the full original packet, all ordinary stage
weights and the same base-product acceptance, off-centre witnesses and
derivative-index attachment. The three compactness caps and the ambient
base end-jet rate are imposed before the sole original selector call.

The base relative evidence refers to the literal retained product choice
named by those returned witnesses. It does not select another chart.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCompactnessSelection

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise GraphCoefficients TrineAmbient
open OrdinaryStage SelectedWeight SelectedEndJets
open NativeBaseStage NativeBaseStageRetained NativeBaseStageLimiting
open NativeBaseStageRelativeEnergyMaslov NativeBaseStageRelativeRetainedPacket
open NativeAllStageRetainedConservation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance compactnessSelectionExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The complete same-output witness for the initial compactness selection.
`family`, `parameter` and `weight` are selected once. Every subsequent field
and every consumer of this record is indexed by those exact data. -/
structure RetainedSelection (axes : Dart E → Vec3)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (heightCap externalCap : ℝ) where
  rate : ℝ
  rate_pos : 0 < rate
  weight : ℝ
  weight_pos : 0 < weight
  weight_height : weight < heightCap
  weight_external : weight < externalCap
  weight_compactness : weight < compactnessCap ε hε hπ
  family : TrineKleinHilbertHeightFamily ε
  parameter : JainFirst.Analysis.HilbertParameters
  packet : OriginalLocalPacket ε hε hπ rate weight family parameter
  localSystem : LocalIndexSystem (family.data parameter) weight
  relative : LocalRelativeChainEnergyIndexAt (family.data parameter) weight
  baseBound : ∃ baseCap, BaseModelWeightCap G φ ε baseCap ∧ weight < baseCap
  stageWeights : ∀ P : OrdinaryStageFamily G φ axes family parameter, StageWeight G φ P weight
  baseNondegenerate : ∀ P : OrdinaryStageFamily G φ axes family parameter,
    NondegeneratePair
      (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
      (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow (P.data ∅) 0)
  baseAdmissible : BaseStageNativeAdmissible G φ axes family parameter weight
  baseCharts : ∀ (P : OrdinaryStageFamily G φ axes family parameter)
      (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
    ∃ C : StripSectionChart (P.data ∅) i o 4 weight,
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
        (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
          Surjective (fderiv ℝ C.sectionMap b)
  gap : HamiltonianChord (family.data parameter) globalTrine globalEquators → ℝ
  acceptance : PairRegularityAcceptance (family.data parameter) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 weight (chordFlow (family.data parameter) 0) gap
  offCenter : ∀ (input output : HamiltonianChord (family.data parameter) globalTrine globalEquators)
    (u : Strip (family.data parameter) input output),
    u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u weight)
  baseIndex : ∀ (P : OrdinaryStageFamily G φ axes family parameter)
    (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
    NativeBaseStageLimiting.baseIndex G φ P localSystem u =
      let Q := retainedBaseProductChoice G φ family parameter P acceptance offCenter i o u
      (fderiv ℝ Q.chart.sectionMap Q.center).index
  baseRate : ℝ
  baseRate_pos : 0 < baseRate
  weight_baseRate : weight < baseRate
  baseEndJets : ∀ (P : OrdinaryStageFamily G φ axes family parameter)
    (i o : mixedStageChord G (P.data ∅) ∅), AmbientEndJets G (P.data ∅) ∅ i o baseRate

/-- The original shared base chart gets its full regularity, Fredholm and
relative-index evidence. Its chart is exactly the one named by this record's
acceptance and off-centre witnesses. -/
theorem RetainedSelection.base_relative
    {axes : Dart E → Vec3} {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    {heightCap externalCap : ℝ}
    (K : RetainedSelection G φ axes ε hε hπ heightCap externalCap)
    (P : OrdinaryStageFamily G φ axes K.family K.parameter) :
    RetainedBaseRelativeEvidence G φ K.family K.parameter P
      (fun i o u ↦ retainedBaseProductChoice G φ K.family K.parameter P
        K.acceptance K.offCenter i o u) :=
  registerInitialBaseProductChoiceRelativeEvidence G φ K.family K.parameter P
    K.acceptance K.offCenter K.packet K.relative

/-- One initial selection retains every original ordinary/base conclusion
and all three compactness caps. An arbitrary positive external cap is still
available for subsequent initial-choice requirements. No selector is rerun
and no already retained weight is shrunk. -/
theorem exists_retainedSelection
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (β : ℝ), 0 < β →
        Nonempty (RetainedSelection G φ axes ε hε hπ cap β) := by
  obtain ⟨cap, hCap, hSelect⟩ :=
    selectedWeightOrder_with_originalPacket_retainedIndex G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro ε hε hπ β hβ
  obtain ⟨baseRate, hBaseRate, hBaseJets⟩ :=
    exists_baseStage_ambientQuotientEndJetsCap G φ hε hπ
  have hBound : 0 < min β (min (compactnessCap ε hε hπ) baseRate) :=
    lt_min hβ (lt_min (compactnessCap_pos ε hε hπ) hBaseRate)
  obtain ⟨rate, hRate, δ, hδ, hδCap, hδSmall, F, aL, hPacket, S,
      hRelative, hBase, hWeight, hND, hNative, hRegular, gap, hAcc, hOff, hIndex⟩ :=
    hSelect hε hπ (min β (min (compactnessCap ε hε hπ) baseRate)) hBound
  have hδBoth : δ < min (compactnessCap ε hε hπ) baseRate :=
    hδSmall.trans_le (min_le_right _ _)
  exact ⟨{
    rate := rate
    rate_pos := hRate
    weight := δ
    weight_pos := hδ
    weight_height := hδCap
    weight_external := hδSmall.trans_le (min_le_left _ _)
    weight_compactness := hδBoth.trans_le (min_le_left _ _)
    family := F
    parameter := aL
    packet := hPacket
    localSystem := S
    relative := hRelative
    baseBound := hBase
    stageWeights := hWeight
    baseNondegenerate := hND
    baseAdmissible := hNative
    baseCharts := hRegular
    gap := gap
    acceptance := hAcc
    offCenter := hOff
    baseIndex := hIndex
    baseRate := baseRate
    baseRate_pos := hBaseRate
    weight_baseRate := hδBoth.trans_le (min_le_right _ _)
    baseEndJets := fun P i o ↦ hBaseJets P i o
  }⟩

end JainFirst.Unconditional.NativeTrineCompactnessSelection
